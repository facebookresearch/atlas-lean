/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary
import Mathlib.Tactic

/-!
# Geometric steady state of short repeat lengths under two-way substitution

McGinty, Balick, Mirkin and Sunyaev (2026) model a genome as a sequence of units, each either a
motif unit `A` or a non-motif unit `B`. Under substitutions alone, each unit turns from `B` into
`A` at rate `μ` (lengthening a repeat of `A`) and from `A` into `B` at rate `ν` (shortening it),
independently of the others. At steady state each unit is then `A` with probability
`p_A = μ / (μ + ν)` and `B` with probability `p_B = ν / (μ + ν)`, independently, so a tract of
exactly `L` units `A`, flanked by units `B`, has frequency proportional to `p_A ^ L`: the
geometric law of short repeat lengths, their Eq. (8).

Here a unit's state is an element of `Fin 2`, with `0` for `B` and `1` for `A`, and a sequence of
`n` units is a configuration `σ : Fin n → Fin 2`.

## Main definitions

* `unitRate μ ν`: the rate matrix `!![-μ, μ; ν, -ν]` of one unit.
* `unitLaw μ ν`: the vector `(ν / (μ + ν), μ / (μ + ν))`.
* `seqRate μ ν n`: the rate matrix of `n` units that change state one at a time, each by
  `unitRate μ ν`.
* `seqLaw μ ν n`: the product law `σ ↦ ∏_j unitLaw μ ν (σ j)`.
* `IsTract i L σ`: units `i` and `i + L + 1` are in state `0` and the `L` units between them in
  state `1`.

## Main results

* `unitLaw_isStationary`: for `μ ≥ 0` and `ν > 0`, `unitRate μ ν` is a rate matrix, `unitLaw μ ν`
  is in detailed balance with it and invariant under its transition semigroup, and it is the only
  probability vector `ρ` with `ρ ᵥ* unitRate μ ν = 0`.
* `seqLaw_isStationary`: for `μ > 0`, `ν > 0` and every `n`, `seqRate μ ν n` is a rate matrix,
  `seqLaw μ ν n` is invariant under its transition semigroup, and it is the only probability
  vector `ρ` with `ρ ᵥ* seqRate μ ν n = 0`.
* `sum_seqLaw_isTract`: for `μ + ν ≠ 0` and `i + L + 1 < n`, the configurations with
  `IsTract i L` have total `seqLaw`-weight `p_B ^ 2 * p_A ^ L`; for `L ≥ 1` and `i' + 2 < n`, this
  is `p_A ^ (L - 1)` times the weight of `IsTract i' 1`.
* `sum_isTract_of_stationary`: for `μ > 0`, `ν > 0` and `i + L + 1 < n`, every probability vector
  `ρ` with `ρ ᵥ* seqRate μ ν n = 0` gives the configurations with `IsTract i L` total weight
  `p_B ^ 2 * p_A ^ L`.

## Implementation notes

The stationary law of one unit is `ProbabilityTheory.finite_birth_death_stationary_law` for the
chain on `{0, 1}`, whose upward rate is `μ` and downward rate `ν`. The matrix `unitRate μ ν` is
the two-state generator `!![-λ₀, λ₀; λ₁, -λ₁]` of `ProbabilityTheory.ctmcTransition_twoStateRate`
with `λ₀ = μ` and `λ₁ = ν`, and `unitLaw μ ν` is its vector `π`.

For the sequence, write `φ = 1_{A} - p_A` and `f_S σ = ∏_{j ∈ S} φ (σ j)` for a set `S` of units.
Each unit's rate matrix maps `φ` to `-(μ + ν) φ`, so `seqRate μ ν n` maps `f_S` to
`-(μ + ν) |S| f_S`. Hence a vector `ρ` with `ρ ᵥ* seqRate μ ν n = 0` has `ρ ⬝ᵥ f_S = 0` for every
nonempty `S`. The indicator of a configuration `τ` expands as
`seqLaw μ ν n τ * ∑_S (∏_{j ∈ S} φ (τ j) / (p_A p_B)) f_S`, so `ρ τ` is determined by the
`ρ ⬝ᵥ f_S`: a probability vector with `ρ ᵥ* seqRate μ ν n = 0` is `seqLaw μ ν n`, and
`seqLaw μ ν n`, for which `seqLaw μ ν n ⬝ᵥ f_S = 0` for every nonempty `S`, has
`seqLaw μ ν n ᵥ* seqRate μ ν n = 0`.

A tract is located by the position `i` of its left flanking unit, and the statements about tracts
take its flanking units inside the sequence, `i + L + 1 < n`.

## References

* R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, *Inherent instability of simple DNA
  repeats shapes an evolutionarily stable distribution of repeat lengths*, Nature Communications
  17 (2026), 93 (published online 9 December 2025; PMC12769509, the version read): Methods,
  "Analytic modeling of repeat length dynamics", "Short repeat regime", Eq. (8); Supplementary
  Information, Supplementary Note, section 3, Eq. (S10).
-/

@[expose] public noncomputable section

open Finset Matrix ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.ShortRepeatSteadyState

/-- **Two-way substitution: rate matrix of one unit.** For reals $\mu$ and $\nu$, `unitRate μ ν`
is the matrix $Q$ indexed by the states $0$ and $1$ (`Fin 2`) with $Q_{00} = -\mu$,
$Q_{01} = \mu$, $Q_{10} = \nu$ and $Q_{11} = -\nu$.

Source: introduced here, for the substitutions of R. J. McGinty, D. J. Balick, S. M. Mirkin and
S. R. Sunyaev, Nature Communications 17 (2026), 93 (PMC12769509, the version read), with the
state $0$ for a non-motif unit $B$ and $1$ for a motif unit $A$, which have there rate $\mu$ for
the lengthening substitution, from $B$ to $A$, and rate $\nu$ for the shortening one, from $A$
to $B$ (Methods, "Analytic modeling of repeat length dynamics", "Short repeat regime"). -/
def unitRate (μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-μ, μ; ν, -ν]

/-- **Two-way substitution: stationary law of one unit.** For reals $\mu$ and $\nu$,
`unitLaw μ ν` is the vector $(\nu / (\mu + \nu), \mu / (\mu + \nu))$ indexed by the states $0$
and $1$, with a quotient by $0$ read as $0$.

Source: introduced here, for the probabilities $p_B = \nu / (\mu + \nu)$ of a non-motif unit $B$
(state $0$) and $p_A = \mu / (\mu + \nu)$ of a motif unit $A$ (state $1$) of R. J. McGinty,
D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17 (2026), 93 (PMC12769509,
the version read), which are defined there for the substitution rates $\mu$ and $\nu$ (Methods,
"Analytic modeling of repeat length dynamics", "Short repeat regime"). -/
def unitLaw (μ ν : ℝ) : Fin 2 → ℝ :=
  ![ν / (μ + ν), μ / (μ + ν)]

/-- **Two-way substitution: rate matrix of a sequence.** For reals $\mu$ and $\nu$ and a natural
number $n$, `seqRate μ ν n` is the matrix indexed by the configurations $\sigma$
(`Fin n → Fin 2`), which give each of the $n$ units a state $0$ or $1$. Its entry at
$(\sigma, \tau)$ is the sum, over the units $i$ and the states $b$ such that $\tau$ is $\sigma$
with the state of unit $i$ replaced by $b$ (`Function.update σ i b`), of the entry of
`unitRate μ ν` at $(\sigma_i, b)$.

Source: introduced here, for a sequence of units under two-way substitutions alone of
R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17 (2026), 93
(PMC12769509, the version read), which is described there for the whole genome, each unit
substituted at the rates $\mu$ and $\nu$ (Methods, "Analytic modeling of repeat length dynamics",
"Short repeat regime"). -/
def seqRate (μ ν : ℝ) (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ :=
  fun σ τ => ∑ i, ∑ b, if τ = Function.update σ i b then unitRate μ ν (σ i) b else 0

/-- **Two-way substitution: product law of a sequence.** For reals $\mu$ and $\nu$, a natural
number $n$ and a configuration $\sigma$ (`Fin n → Fin 2`), `seqLaw μ ν n σ` is the product
$\prod_j u_{\sigma_j}$ over the $n$ units $j$, where $u$ denotes the vector `unitLaw μ ν`.

Source: introduced here, for the genome "randomly sampled between A and B bases with
probability $p_A=\mu/(\mu+\nu)$ and $p_B=\nu/(\mu+\nu)$, respectively" of R. J. McGinty,
D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17 (2026), 93 (PMC12769509,
the version read), which is described there as the steady state of the whole genome under
two-way substitutions (Methods, "Analytic modeling of repeat length dynamics", "Short repeat
regime"). -/
def seqLaw (μ ν : ℝ) (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∏ j, unitLaw μ ν (σ j)

/-- **Tract of exactly $L$ motif units.** For natural numbers $i$, $L$ and $n$ and a configuration
$\sigma$ (`Fin n → Fin 2`), `IsTract i L σ` holds when every unit $j$ with $i \le j \le i + L + 1$
is in state $0$ if $j = i$ or $j = i + L + 1$, and in state $1$ otherwise.

Source: introduced here, for an uninterrupted tract of exactly $L$ motif units $A$ (state $1$),
flanked by non-motif units $B$ (state $0$), of R. J. McGinty, D. J. Balick, S. M. Mirkin and
S. R. Sunyaev, Nature Communications 17 (2026), 93 (PMC12769509, the version read), which is
described there as "a contiguous sequence of A bases that is L bases (or repeated units) long and
adjacent to a B base on either side" (Supplementary Note, section 3). -/
def IsTract (i L : ℕ) {n : ℕ} (σ : Fin n → Fin 2) : Prop :=
  ∀ j : Fin n, i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
    σ j = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1

instance (i L n : ℕ) : DecidablePred (IsTract i L (n := n)) := fun σ => by
  unfold IsTract
  infer_instance

/-- **Stationary law of one unit under two-way substitution.** For reals `μ ≥ 0` and `ν > 0`:
`unitRate μ ν` is a rate matrix; `unitLaw μ ν` is in detailed balance with it and invariant under
its transition semigroup, `unitLaw μ ν ᵥ* ctmcTransition (unitRate μ ν) t = unitLaw μ ν` for
every real `t`; and a vector `ρ : Fin 2 → ℝ` satisfies `ρ ≥ 0`, `ρ 0 + ρ 1 = 1` and
`ρ ᵥ* unitRate μ ν = 0` exactly when `ρ = unitLaw μ ν`.

Source: R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17
(2026), 93 (PMC12769509, the version read), Methods, "Analytic modeling of repeat length
dynamics", "Short repeat regime", stated there for the whole genome under two-way substitutions
at rates `μ` and `ν`, whose steady state has a unit `A` with probability `p_A = μ / (μ + ν)` and
`B` with probability `p_B = ν / (μ + ν)`. Derived here for one unit, from the stationary law of a
finite birth–death chain, with `μ ≥ 0` and `ν > 0`. -/
theorem unitLaw_isStationary {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 < ν) :
    IsRateMatrix (unitRate μ ν) ∧ IsDetailedBalance (unitLaw μ ν) (unitRate μ ν) ∧
      (∀ t, unitLaw μ ν ᵥ* ctmcTransition (unitRate μ ν) t = unitLaw μ ν) ∧
      ∀ ρ : Fin 2 → ℝ, ((∀ a, 0 ≤ ρ a) ∧ ∑ a, ρ a = 1 ∧ ρ ᵥ* unitRate μ ν = 0) ↔
        ρ = unitLaw μ ν := by
  have hQ : IsRateMatrix (unitRate μ ν) := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [unitRate] at hij ⊢ <;> linarith
    · fin_cases i <;> simp [unitRate, Fin.sum_univ_two]
  have hband : ∀ i j : Fin 2, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
      unitRate μ ν i j = 0 := by
    intro i j h1 h2 h3
    fin_cases i <;> fin_cases j <;> simp_all
  have hdeath : ∀ k : Fin 1, 0 < unitRate μ ν k.succ k.castSucc := by
    intro k
    fin_cases k
    simpa [unitRate] using hν
  have h0 : finiteBirthDeathWeight (unitRate μ ν) 0 = 1 := by
    simp [finiteBirthDeathWeight]
  have h1 : finiteBirthDeathWeight (unitRate μ ν) 1 = μ / ν := by
    simp [finiteBirthDeathWeight, unitRate]
  have hsum : μ + ν ≠ 0 := by linarith
  have hν' : ν ≠ 0 := hν.ne'
  have hπ0 : finiteBirthDeathWeight (unitRate μ ν) 0 /
      ∑ j, finiteBirthDeathWeight (unitRate μ ν) j = ν / (μ + ν) := by
    rw [Fin.sum_univ_two, h0, h1]
    field_simp
    ring
  have hπ1 : finiteBirthDeathWeight (unitRate μ ν) 1 /
      ∑ j, finiteBirthDeathWeight (unitRate μ ν) j = μ / (μ + ν) := by
    rw [Fin.sum_univ_two, h0, h1]
    field_simp
    ring
  have hπ : (fun i => finiteBirthDeathWeight (unitRate μ ν) i /
      ∑ j, finiteBirthDeathWeight (unitRate μ ν) j) = unitLaw μ ν := by
    funext i
    fin_cases i
    · exact hπ0
    · exact hπ1
  have h := finite_birth_death_stationary_law hQ hband hdeath
  simp only [hπ] at h
  exact ⟨hQ, h.1, h.2.1, h.2.2.1⟩

section Sequence

variable {μ ν : ℝ} {n : ℕ}

/-- The centered indicator `φ = 1_{A} - p_A` of a unit. -/
private def phi (μ ν : ℝ) (a : Fin 2) : ℝ :=
  (if a = 1 then 1 else 0) - μ / (μ + ν)

/-- The product `f_S σ = ∏_{j ∈ S} φ (σ j)`. -/
private def prodPhi (μ ν : ℝ) (S : Finset (Fin n)) (σ : Fin n → Fin 2) : ℝ :=
  ∏ j ∈ S, phi μ ν (σ j)

/-- The rate matrix of a sequence applied to a vector `f`. -/
private theorem sum_seqRate_mul (σ : Fin n → Fin 2) (f : (Fin n → Fin 2) → ℝ) :
    ∑ τ, seqRate μ ν n σ τ * f τ =
      ∑ i, ∑ b, unitRate μ ν (σ i) b * f (Function.update σ i b) := by
  simp only [seqRate, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

private theorem sum_unitRate_mul_phi (hμν : μ + ν ≠ 0) (a : Fin 2) :
    ∑ b, unitRate μ ν a b * phi μ ν b = -(μ + ν) * phi μ ν a := by
  fin_cases a <;> simp [unitRate, phi, Fin.sum_univ_two] <;> field_simp <;> ring

private theorem sum_unitRate (a : Fin 2) : ∑ b, unitRate μ ν a b = 0 := by
  fin_cases a <;> simp [unitRate, Fin.sum_univ_two]

/-- Each `f_S` is an eigenvector of the rate matrix of a sequence. -/
private theorem seqRate_mulVec_prodPhi (hμν : μ + ν ≠ 0) (S : Finset (Fin n)) :
    seqRate μ ν n *ᵥ prodPhi μ ν S = (-(μ + ν) * S.card) • prodPhi μ ν S := by
  funext σ
  have hstep : ∀ i, ∑ b, unitRate μ ν (σ i) b * prodPhi μ ν S (Function.update σ i b) =
      if i ∈ S then -(μ + ν) * prodPhi μ ν S σ else 0 := by
    intro i
    by_cases hi : i ∈ S
    · have hupd : ∀ b, prodPhi μ ν S (Function.update σ i b) =
          phi μ ν b * ∏ j ∈ S.erase i, phi μ ν (σ j) := by
        intro b
        unfold prodPhi
        rw [← Finset.mul_prod_erase S _ hi]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [hupd, hi, ite_true]
      calc ∑ b, unitRate μ ν (σ i) b * (phi μ ν b * ∏ j ∈ S.erase i, phi μ ν (σ j))
          = (∑ b, unitRate μ ν (σ i) b * phi μ ν b) * ∏ j ∈ S.erase i, phi μ ν (σ j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = -(μ + ν) * (phi μ ν (σ i) * ∏ j ∈ S.erase i, phi μ ν (σ j)) := by
            rw [sum_unitRate_mul_phi hμν]
            ring
        _ = -(μ + ν) * prodPhi μ ν S σ := by
            rw [prodPhi, ← Finset.mul_prod_erase S (fun j => phi μ ν (σ j)) hi]
    · have hupd : ∀ b, prodPhi μ ν S (Function.update σ i b) = prodPhi μ ν S σ := by
        intro b
        unfold prodPhi
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (fun h : j = i => hi (h ▸ hj))]
      simp only [hupd, hi, ite_false, ← Finset.sum_mul, sum_unitRate, zero_mul]
  change ∑ τ, seqRate μ ν n σ τ * prodPhi μ ν S τ = (-(μ + ν) * S.card) * prodPhi μ ν S σ
  rw [sum_seqRate_mul]
  simp only [hstep]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The coefficient `φ b / (p_A p_B)` of the expansion of an indicator. -/
private def coef (μ ν : ℝ) (b : Fin 2) : ℝ :=
  phi μ ν b / (μ / (μ + ν) * (ν / (μ + ν)))

/-- The indicator of a unit's state, expanded along `1` and `φ`. -/
private theorem ite_eq_unitLaw_mul (hμ : 0 < μ) (hν : 0 < ν) (a b : Fin 2) :
    (if a = b then (1 : ℝ) else 0) = unitLaw μ ν b * (1 + coef μ ν b * phi μ ν a) := by
  have hs : μ + ν ≠ 0 := by linarith
  have hμ' : μ ≠ 0 := hμ.ne'
  have hν' : ν ≠ 0 := hν.ne'
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hphi0 : phi μ ν 0 = -(μ / (μ + ν)) := by simp [phi]
  have hphi1 : phi μ ν 1 = ν / (μ + ν) := by
    simp only [phi, ite_true]
    field_simp
    ring
  have hu0 : unitLaw μ ν 0 = ν / (μ + ν) := rfl
  have hu1 : unitLaw μ ν 1 = μ / (μ + ν) := rfl
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, coef]
  · rw [ite_eq_left trivial, hu0, hphi0]
    field_simp
    ring
  · rw [ite_eq_right h10.symm, hu1, hphi0, hphi1]
    field_simp
    ring
  · rw [ite_eq_right h10, hu0, hphi0, hphi1]
    field_simp
    ring
  · rw [ite_eq_left trivial, hu1, hphi1]
    field_simp

/-- A vector on the configurations is determined by its products with the `f_S`. -/
private theorem eq_sum_powerset (hμ : 0 < μ) (hν : 0 < ν) (η : (Fin n → Fin 2) → ℝ)
    (τ : Fin n → Fin 2) :
    η τ = seqLaw μ ν n τ * ∑ S ∈ (univ : Finset (Fin n)).powerset,
      (∏ j ∈ S, coef μ ν (τ j)) * (η ⬝ᵥ prodPhi μ ν S) := by
  have hind : ∀ σ : Fin n → Fin 2, (if σ = τ then (1 : ℝ) else 0) =
      seqLaw μ ν n τ * ∑ S ∈ (univ : Finset (Fin n)).powerset,
        (∏ j ∈ S, coef μ ν (τ j)) * prodPhi μ ν S σ := by
    intro σ
    have hprod : (if σ = τ then (1 : ℝ) else 0) = ∏ j, (if σ j = τ j then (1 : ℝ) else 0) := by
      rw [Fintype.prod_boole]
      simp [funext_iff]
    rw [hprod]
    simp only [ite_eq_unitLaw_mul hμ hν]
    rw [Finset.prod_mul_distrib, Finset.prod_one_add, seqLaw]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prodPhi, ← Finset.prod_mul_distrib]
  calc η τ = ∑ σ, η σ * (if σ = τ then (1 : ℝ) else 0) := by simp
    _ = ∑ σ, η σ * (seqLaw μ ν n τ * ∑ S ∈ (univ : Finset (Fin n)).powerset,
          (∏ j ∈ S, coef μ ν (τ j)) * prodPhi μ ν S σ) := by simp only [hind]
    _ = seqLaw μ ν n τ * ∑ S ∈ (univ : Finset (Fin n)).powerset,
          (∏ j ∈ S, coef μ ν (τ j)) * (η ⬝ᵥ prodPhi μ ν S) := by
        simp only [dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => ?_
        ring

private theorem sum_unitLaw (hμν : μ + ν ≠ 0) : ∑ a, unitLaw μ ν a = 1 := by
  simp only [Fin.sum_univ_two, unitLaw, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

private theorem unitLaw_nonneg (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (a : Fin 2) : 0 ≤ unitLaw μ ν a := by
  have h : 0 ≤ μ + ν := add_nonneg hμ hν
  fin_cases a
  · exact div_nonneg hν h
  · exact div_nonneg hμ h

private theorem sum_unitLaw_mul_phi (hμν : μ + ν ≠ 0) : ∑ a, unitLaw μ ν a * phi μ ν a = 0 := by
  simp [Fin.sum_univ_two, unitLaw, phi]
  field_simp
  ring

/-- The sum over the configurations of a product of functions of the units' states. -/
private theorem sum_prod (g : Fin n → Fin 2 → ℝ) :
    ∑ σ : Fin n → Fin 2, ∏ j, g j (σ j) = ∏ j, ∑ a, g j a := by
  rw [← Finset.sum_prod_piFinset, Fintype.piFinset_univ]

private theorem dotProduct_seqLaw_prodPhi (hμν : μ + ν ≠ 0) {S : Finset (Fin n)}
    (hS : S.Nonempty) : seqLaw μ ν n ⬝ᵥ prodPhi μ ν S = 0 := by
  have h : ∀ σ : Fin n → Fin 2, seqLaw μ ν n σ * prodPhi μ ν S σ =
      ∏ j, unitLaw μ ν (σ j) * (if j ∈ S then phi μ ν (σ j) else 1) := by
    intro σ
    rw [seqLaw, prodPhi, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  rw [dotProduct]
  simp only [h]
  rw [sum_prod (fun j a => unitLaw μ ν a * if j ∈ S then phi μ ν a else 1)]
  obtain ⟨j, hj⟩ := hS
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [hj, ite_true]
  exact sum_unitLaw_mul_phi hμν

/-- **Stationary law of a sequence under two-way substitution.** For reals `μ > 0` and `ν > 0`
and `n : ℕ`: `seqRate μ ν n` is a rate matrix; `seqLaw μ ν n` is invariant under its transition
semigroup, `seqLaw μ ν n ᵥ* ctmcTransition (seqRate μ ν n) t = seqLaw μ ν n` for every real `t`;
and a vector `ρ` on the configurations `Fin n → Fin 2` satisfies `ρ ≥ 0`, `∑_σ ρ σ = 1` and
`ρ ᵥ* seqRate μ ν n = 0` exactly when `ρ = seqLaw μ ν n`.

Source: R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17
(2026), 93 (PMC12769509, the version read), Methods, "Analytic modeling of repeat length
dynamics", "Short repeat regime", stated there for the whole genome under two-way substitutions,
whose steady state is "equivalent to the probability of randomly assembling specific strings of
length `L` when the whole genome is randomly sampled between A and B bases with probability
`p_A = μ / (μ + ν)` and `p_B = ν / (μ + ν)`". Derived here for a sequence of `n` units, each
substituted independently at the rates `μ > 0` and `ν > 0`. -/
theorem seqLaw_isStationary (hμ : 0 < μ) (hν : 0 < ν) (n : ℕ) :
    IsRateMatrix (seqRate μ ν n) ∧
      (∀ t, seqLaw μ ν n ᵥ* ctmcTransition (seqRate μ ν n) t = seqLaw μ ν n) ∧
      ∀ ρ : (Fin n → Fin 2) → ℝ, ((∀ σ, 0 ≤ ρ σ) ∧ ∑ σ, ρ σ = 1 ∧ ρ ᵥ* seqRate μ ν n = 0) ↔
        ρ = seqLaw μ ν n := by
  have hμν : μ + ν ≠ 0 := by linarith
  have hcoef : ∀ S : Finset (Fin n), S.Nonempty → -(μ + ν) * (S.card : ℝ) ≠ 0 := by
    intro S hS
    exact mul_ne_zero (neg_ne_zero.mpr hμν) (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  -- A vector `η` with `η ᵥ* seqRate μ ν n = 0` has `η ⬝ᵥ f_S = 0` for every nonempty `S`.
  have hkill : ∀ η : (Fin n → Fin 2) → ℝ, ∀ S : Finset (Fin n),
      (η ᵥ* seqRate μ ν n) ⬝ᵥ prodPhi μ ν S = (-(μ + ν) * S.card) * (η ⬝ᵥ prodPhi μ ν S) := by
    intro η S
    rw [← dotProduct_mulVec, seqRate_mulVec_prodPhi hμν, dotProduct_smul, smul_eq_mul]
  have hstat : seqLaw μ ν n ᵥ* seqRate μ ν n = 0 := by
    funext τ
    rw [eq_sum_powerset hμ hν (seqLaw μ ν n ᵥ* seqRate μ ν n) τ, Pi.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => ?_)
    rw [hkill]
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    · rw [dotProduct_seqLaw_prodPhi hμν hS]
      ring
  have hrate : IsRateMatrix (seqRate μ ν n) := by
    refine ⟨fun σ τ hστ => ?_, fun σ => ?_⟩
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => ?_
      split_ifs with h
      · have hb : σ i ≠ b := by
          intro hb
          apply hστ
          rw [h, ← hb, Function.update_eq_self]
        have := (unitLaw_isStationary hμ.le hν).1.nonneg_of_ne hb
        exact this
      · exact le_rfl
    · have h := sum_seqRate_mul (μ := μ) (ν := ν) σ (fun _ => 1)
      simp only [mul_one] at h
      rw [h]
      exact Finset.sum_eq_zero fun i _ => sum_unitRate (σ i)
  refine ⟨hrate, (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition _ _).mp hstat, fun ρ => ?_⟩
  constructor
  · rintro ⟨-, hsum, hρ⟩
    funext τ
    rw [eq_sum_powerset hμ hν ρ τ]
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · have : ρ ⬝ᵥ prodPhi μ ν ∅ = 1 := by
        simp only [dotProduct, prodPhi, Finset.prod_empty, mul_one]
        exact hsum
      simp [this]
    · intro S _ hS
      have h := hkill ρ S
      rw [hρ, zero_dotProduct] at h
      have h0 : ρ ⬝ᵥ prodPhi μ ν S = 0 := by
        rcases (mul_eq_zero.mp h.symm) with h' | h'
        · exact absurd h' (hcoef S (Finset.nonempty_iff_ne_empty.mpr hS))
        · exact h'
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  · rintro rfl
    refine ⟨fun σ => Finset.prod_nonneg fun j _ => unitLaw_nonneg hμ.le hν.le (σ j), ?_, hstat⟩
    unfold seqLaw
    rw [sum_prod]
    simp [sum_unitLaw hμν]

end Sequence

/-- The weight of the configurations with a tract, as a product over the units. -/
private theorem sum_seqLaw_isTract_eq_prod {μ ν : ℝ} (hμν : μ + ν ≠ 0) (i L n : ℕ) :
    ∑ σ ∈ univ.filter (IsTract i L (n := n)), seqLaw μ ν n σ =
      ∏ j : Fin n, if i ≤ (j : ℕ) ∧ (j : ℕ) ≤ i + L + 1 then
        unitLaw μ ν (if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1) else 1 := by
  have hind : ∀ σ : Fin n → Fin 2, (if IsTract i L σ then seqLaw μ ν n σ else 0) =
      ∏ j, (unitLaw μ ν (σ j) * if (i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
        σ j = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1) then 1 else 0) := by
    intro σ
    rw [Finset.prod_mul_distrib, Fintype.prod_boole, seqLaw]
    by_cases h : IsTract i L σ
    · have h' : ∀ j : Fin n, i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
          σ j = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1 := h
      simp only [eq_true h, eq_true h', ite_true, mul_one]
    · have h' : ¬ ∀ j : Fin n, i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
          σ j = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1 := h
      simp only [eq_false h, eq_false h', ite_false, mul_zero]
  rw [Finset.sum_filter]
  simp only [hind]
  rw [sum_prod (fun j a => unitLaw μ ν a * if (i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
    a = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1) then 1 else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : i ≤ (j : ℕ) ∧ (j : ℕ) ≤ i + L + 1
  · rw [ite_eq_left hj]
    simp [hj.1, hj.2]
  · rw [ite_eq_right hj]
    have himp : ∀ a : Fin 2, (i ≤ (j : ℕ) → (j : ℕ) ≤ i + L + 1 →
        a = if (j : ℕ) = i ∨ (j : ℕ) = i + L + 1 then 0 else 1) :=
      fun a h1 h2 => absurd ⟨h1, h2⟩ hj
    rw [Finset.sum_congr rfl fun a _ => by rw [ite_eq_left (himp a), mul_one]]
    exact sum_unitLaw hμν

/-- **Geometric frequency of tracts at steady state.** For reals `μ` and `ν` with `μ + ν ≠ 0` and
`i L n : ℕ` with `i + L + 1 < n`, the configurations `σ : Fin n → Fin 2` with `IsTract i L σ` have
total `seqLaw μ ν n`-weight `p_B ^ 2 * p_A ^ L`, where `p_A = μ / (μ + ν)` and
`p_B = ν / (μ + ν)`. Moreover, if `L ≥ 1` and `i' + 2 < n`, this weight is `p_A ^ (L - 1)` times
the total weight of the configurations with `IsTract i' 1`.

Source: R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17
(2026), 93 (PMC12769509, the version read), Methods, "Analytic modeling of repeat length
dynamics", "Short repeat regime", Eq. (8), `P_{L ≪ 10} ∝ (μ / (μ + ν)) ^ L`, stated there for
the frequency of tracts of `L ≪ 10` motif units under two-way substitutions, with the
normalization fixed by the tracts of one unit; Supplementary Note, section 3, Eq. (S10),
`P_L = N (μ / (μ + ν)) ^ L (ν / (μ + ν))`. Derived here: the weight `p_B ^ 2 * p_A ^ L` of a
tract at any position inside a sequence of `n` units under `seqLaw μ ν n`, for every `L`, and its
ratio to the weight of a tract of one unit. -/
theorem sum_seqLaw_isTract {μ ν : ℝ} (hμν : μ + ν ≠ 0) {i L n : ℕ} (h : i + L + 1 < n) :
    ∑ σ ∈ univ.filter (IsTract i L (n := n)), seqLaw μ ν n σ =
        (ν / (μ + ν)) ^ 2 * (μ / (μ + ν)) ^ L ∧
      ∀ {i' : ℕ}, i' + 2 < n → 1 ≤ L →
        ∑ σ ∈ univ.filter (IsTract i L (n := n)), seqLaw μ ν n σ =
          (μ / (μ + ν)) ^ (L - 1) * ∑ σ ∈ univ.filter (IsTract i' 1 (n := n)), seqLaw μ ν n σ := by
  have key : ∀ {i L : ℕ}, i + L + 1 < n →
      ∑ σ ∈ univ.filter (IsTract i L (n := n)), seqLaw μ ν n σ =
        (ν / (μ + ν)) ^ 2 * (μ / (μ + ν)) ^ L := by
    intro i L h
    rw [sum_seqLaw_isTract_eq_prod hμν, Fin.prod_univ_eq_prod_range
      (fun k => if i ≤ k ∧ k ≤ i + L + 1 then
        unitLaw μ ν (if k = i ∨ k = i + L + 1 then 0 else 1) else 1) n]
    rw [← Finset.prod_filter]
    have hfilter : (range n).filter (fun k => i ≤ k ∧ k ≤ i + L + 1) =
        insert i (insert (i + L + 1) (Ioo i (i + L + 1))) := by
      ext k
      simp only [mem_filter, mem_range, mem_insert, mem_Ioo]
      omega
    rw [hfilter, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hIoo : ∏ k ∈ Ioo i (i + L + 1),
        unitLaw μ ν (if k = i ∨ k = i + L + 1 then 0 else 1) = (μ / (μ + ν)) ^ L := by
      rw [Finset.prod_congr rfl (g := fun _ => μ / (μ + ν)), Finset.prod_const, Nat.card_Ioo]
      · congr 1
        omega
      · intro k hk
        rw [mem_Ioo] at hk
        rw [ite_eq_right (by omega)]
        simp [unitLaw]
    rw [hIoo]
    simp only [true_or, or_true, ite_true, unitLaw, Matrix.cons_val_zero]
    ring
  refine ⟨key h, fun {i'} hi' hL => ?_⟩
  rw [key h, key (by omega : i' + 1 + 1 < n)]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- **Geometric law of short repeat lengths at steady state.** For reals `μ > 0` and `ν > 0`,
`i L n : ℕ` with `i + L + 1 < n`, and a vector `ρ ≥ 0` on the configurations `Fin n → Fin 2` with
`∑_σ ρ σ = 1` and `ρ ᵥ* seqRate μ ν n = 0`, the configurations `σ` with `IsTract i L σ` have total
`ρ`-weight `p_B ^ 2 * p_A ^ L`, where `p_A = μ / (μ + ν)` and `p_B = ν / (μ + ν)`.

Source: R. J. McGinty, D. J. Balick, S. M. Mirkin and S. R. Sunyaev, Nature Communications 17
(2026), 93 (PMC12769509, the version read), Methods, "Analytic modeling of repeat length
dynamics", "Short repeat regime", Eq. (8), `P_{L ≪ 10} ∝ (μ / (μ + ν)) ^ L`, stated there for
the frequency of repeats of `L ≪ 10` units at steady state under two-way substitutions, with the
effects of expansion, contraction and non-motif insertion neglected; Supplementary Note,
section 3, Eq. (S10). Derived here: the weight `p_B ^ 2 * p_A ^ L` of a tract at any position
inside a sequence of `n` units at steady state, for every `L`. -/
theorem sum_isTract_of_stationary {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) {i L n : ℕ}
    (h : i + L + 1 < n) {ρ : (Fin n → Fin 2) → ℝ} (hρ0 : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∑ σ, ρ σ = 1)
    (hρ : ρ ᵥ* seqRate μ ν n = 0) :
    ∑ σ ∈ univ.filter (IsTract i L (n := n)), ρ σ = (ν / (μ + ν)) ^ 2 * (μ / (μ + ν)) ^ L := by
  obtain rfl := ((seqLaw_isStationary hμ hν n).2.2 ρ).mp ⟨hρ0, hρ1, hρ⟩
  exact (sum_seqLaw_isTract (by linarith) h).1

end Domains.Biology.PopulationGenetics.ShortRepeatSteadyState
