/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Linear
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds

/-!
# Day–night commuting metapopulation SIR model

`K` cities, here a finite type `ι`, have populations `n_i` and a commuting matrix
`P = (p_ij)`: `p_ij` is the fraction of the residents of city `i` who spend the day in city `j`,
and `P` is row-stochastic. A switch `α(t)` is `1` at night, when the cities do not interact,
and `0` by day, when commuters meet the infectious people of the city where they work. With the
effective daytime population `P_j^eff = ∑_k p_kj n_k` and the effective daytime prevalence
`I_j^eff = (∑_k p_kj I_k n_k) / P_j^eff` of city `j`, the fractions `S_i`, `I_i`, `R_i` of
susceptible, infectious and recovered residents of city `i` follow

  `S_i' = μ - α β_i S_i I_i - (1 - α) S_i ∑_j β_j p_ij I_j^eff - μ S_i`,

  `I_i' = α β_i S_i I_i + (1 - α) S_i ∑_j β_j p_ij I_j^eff - (γ + μ) I_i`,

  `R_i' = γ I_i - μ R_i`

(`field`), where `β_i` is the infection rate of city `i`, `γ` the recovery rate and `μ` the
birth and death rate. A constant `α ∈ [0, 1]`, the fraction of time spent at home, gives the
time-averaged system.

For admissible parameters (`Parameters.IsAdmissible`: `n > 0`, `P` row-stochastic,
`β, γ, μ ≥ 0` and `γ + μ > 0`) on a nonempty set of cities and for `α ∈ [0, 1]`,
`reproduction_number_bounds` states:

* the set `C` of states with nonnegative entries and `S_i + I_i + R_i = 1` in every city is
  positively invariant for the switched model, where `α` takes a value in `[0, 1]` on each of the
  intervals between nondecreasing switching times (`IsSwitchedSolution`): on each interval the
  polyhedron `C` is invariant by Nagumo's theorem (`MathlibExt.Analysis.ODE.mapsTo_polyhedron`),
  and induction over the intervals concludes;
* the disease-free state `S_i = 1`, `I_i = R_i = 0` is an equilibrium; with the infected
  compartments `I_i`, the field splits into new infections
  `ℱ_i = α β_i S_i I_i + (1 - α) S_i ∑_j β_j p_ij I_j^eff` and other transfers
  `𝒱_i = (γ + μ) I_i`, whose Jacobians there are
  `F = α diag(β) + (1 - α) P diag(β_j / P_j^eff) Pᵀ diag(n)` and `V = (γ + μ) 1`;
* `F ≥ 0`, `V` is a nonsingular M-matrix, `F V⁻¹ = (γ + μ)⁻¹ F`, `F V⁻¹` is positively
  symmetrizable (`Matrix.IsPosSymmetrizable`), with the weights `n`, as `n_i F_il = n_l F_li`, so
  every complex eigenvalue of `F V⁻¹` is real
  (`Matrix.IsPosSymmetrizable.im_eq_zero_of_mem_spectrum`), and the `i`-th row sum of `F V⁻¹` is
  `α R_0^i + (1 - α) ∑_k p_ik R_0^k`, where `R_0^i = β_i / (γ + μ)` is the reproduction number of
  city `i` in isolation;
* the basic reproduction number `R₀ = ρ(F V⁻¹)` (`NextGenerationMatrix.R0`) lies between the least
  and the largest of these row sums (`Matrix.ofReal_inf'_rowSum_le_spectralRadius`,
  `Matrix.spectralRadius_le_ofReal_sup'_rowSum`), so between `min_i R_0^i` and `max_i R_0^i`;
* if city `c` is a capital whose residents stay at home and the residents of every other city
  work at home or in the capital, `F` is the diagonal matrix with entries
  `d_i = α β_i + (1 - α) p_ii β_i (1 - δ_ic)` plus the matrix
  `(1 - α) (β_c / P_c^eff) u (n ⊙ u)ᵀ` of rank at most one, `u_i = p_ic`; so, with
  `ξ = max_i d_i`, `ξ / (γ + μ) ≤ R₀ ≤ (ξ + (1 - α) (β_c / P_c^eff) ∑_i n_i p_ic²) / (γ + μ)`,
  by the diagonal entries of `F V⁻¹` (`Matrix.ofReal_diag_le_spectralRadius_of_nonneg`) and by
  `Matrix.spectralRadius_diagonal_add_smul_vecMulVec_le`.

Lean's convention `x / 0 = 0` applies to `P_j^eff = 0`.

## Main definitions

* `Parameters`, `Parameters.IsAdmissible`: the parameters and their standing hypotheses.
* `field`: the vector field, for a value of the switch.
* `IsSwitchedSolution`: solutions of the switched model.

## Main results

* `reproduction_number_bounds`: positive invariance of `C`, the next-generation matrix and its
  row sums, and the bounds on `R₀`, for every network and for a metropolitan area.

## References

* M. S. Aronna and L. M. Moschen, *Optimal vaccination strategies on networks and in
  metropolitan areas*, Infectious Disease Modelling 9 (2024) 1198–1222,
  <https://doi.org/10.1016/j.idm.2024.06.007> (arXiv:2402.00207): model (1), Theorem 2.1,
  Corollary 2.1, Assumption 2.1, Theorem 2.2, Appendix A.1 with Lemma A.1, and
  Proposition B.1.
* P. van den Driessche and J. Watmough, *Reproduction numbers and sub-threshold endemic
  equilibria for compartmental models of disease transmission*, Math. Biosci. 180 (2002)
  29–48.
-/

@[expose] public section

open Matrix Set Finset

namespace Domains.Biology.Epidemiology.CommutingMetapopulationSIR

open MathlibExt.Biology.Epidemiology

/-! ### The model -/

/-- **Parameters of the day–night commuting metapopulation SIR model** on a set `ι` of cities,
with no sign assumptions: the population `n i` of each city, the commuting matrix `P`, whose
entry `P i j` is the fraction of the residents of city `i` who spend the day in city `j`, the
infection rate `β i` of each city, the recovery rate `γ`, and the rate `μ` of births, equal to
the rate of natural deaths.

Source: M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, Section 2.1. -/
structure Parameters (ι : Type*) where
  /-- Population of each city. -/
  n : ι → ℝ
  /-- Commuting matrix: `P i j` is the fraction of residents of city `i` working in city `j`. -/
  P : Matrix ι ι ℝ
  /-- Infection rate of each city. -/
  β : ι → ℝ
  /-- Recovery rate. -/
  γ : ℝ
  /-- Birth rate, equal to the natural death rate. -/
  μ : ℝ

variable {ι : Type*} [Fintype ι]

/-- **Standing hypotheses of the day–night commuting metapopulation SIR model**: every city has
a positive population, the commuting matrix is row-stochastic (nonnegative entries, each row
summing to `1`), the infection rates, the recovery rate `γ` and the birth and death rate `μ` are
nonnegative, and `γ + μ > 0`.

Source: M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, Section 2.1,
where `P` is right stochastic. -/
structure Parameters.IsAdmissible (p : Parameters ι) : Prop where
  n_pos : ∀ i, 0 < p.n i
  P_nonneg : ∀ i j, 0 ≤ p.P i j
  P_rowSum : ∀ i, ∑ j, p.P i j = 1
  β_nonneg : ∀ i, 0 ≤ p.β i
  γ_nonneg : 0 ≤ p.γ
  μ_nonneg : 0 ≤ p.μ
  γ_add_μ_pos : 0 < p.γ + p.μ

-- The effective daytime population `P_j^eff = ∑_k p_kj n_k` of city `j`.
def effectivePopulation (p : Parameters ι) (j : ι) : ℝ :=
  ∑ k, p.P k j * p.n k

-- The effective daytime prevalence `I_j^eff = (∑_k p_kj I_k n_k) / P_j^eff` of city `j`, for
-- the infectious fractions `I` of the residents of the cities (Lean's `x / 0 = 0` applies).
noncomputable def effectivePrevalence (p : Parameters ι) (I : ι → ℝ) (j : ι) : ℝ :=
  (∑ k, p.P k j * I k * p.n k) / effectivePopulation p j

-- The daytime force of infection `∑_j β_j p_ij I_j^eff` on the residents of city `i`.
noncomputable def dayForce (p : Parameters ι) (I : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, p.β j * p.P i j * effectivePrevalence p I j

/-- **Vector field of the day–night commuting metapopulation SIR model.** For a value `a` of the
switch and a state `x`, whose entries `x i 0 = S_i`, `x i 1 = I_i` and `x i 2 = R_i` are the
susceptible, infectious and recovered fractions of the residents of city `i`, the right-hand
side of

  `S_i' = μ - a β_i S_i I_i - (1 - a) S_i ∑_j β_j p_ij I_j^eff - μ S_i`,

  `I_i' = a β_i S_i I_i + (1 - a) S_i ∑_j β_j p_ij I_j^eff - (γ + μ) I_i`,

  `R_i' = γ I_i - μ R_i`,

where `I_j^eff = (∑_k p_kj I_k n_k) / P_j^eff` is the effective daytime prevalence of city `j`
and `P_j^eff = ∑_k p_kj n_k` its effective daytime population, with Lean's convention `x / 0 = 0`
when `P_j^eff = 0`. The value `a = 1` gives the night, when the cities do not interact, `a = 0`
the day, and a constant `a ∈ [0, 1]` the time-averaged system, in which `a` is the fraction of
time spent at home.

Source: M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, model (1). -/
noncomputable def field (p : Parameters ι) (a : ℝ) (x : ι → Fin 3 → ℝ) : ι → Fin 3 → ℝ :=
  fun i =>
    ![p.μ - a * p.β i * x i 0 * x i 1 - (1 - a) * x i 0 * dayForce p (fun k => x k 1) i -
        p.μ * x i 0,
      a * p.β i * x i 0 * x i 1 + (1 - a) * x i 0 * dayForce p (fun k => x k 1) i -
        (p.γ + p.μ) * x i 1,
      p.γ * x i 1 - p.μ * x i 2]

/-- **Solutions of the switched day–night model.** Given times `t k` and values `a k`, the switch
takes the value `a k` on the interval `[t k, t (k + 1)]`. A curve `x` solves the switched model if
on each such interval it is an integral curve (`IsIntegralCurveOn`) of the field `field p (a k)`:
it solves the system `x' = field p (a k) x`, with derivatives within the interval, one-sided at
its ends. When `t k < t (k + 1) < t (k + 2)`, the derivative at `t (k + 1)` within the first of
these intervals is a left derivative, given by the value `a k`, and within the second a right
derivative, given by `a (k + 1)`: the value of the switch at the instant `t (k + 1)` plays no
role. The source's day–night switch, `1` at night and `0` by day, takes values `a k ∈ {0, 1}`.

Source: M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, model (1) and the
proof of Proposition B.1, with `α` constant on intervals. -/
def IsSwitchedSolution (p : Parameters ι) (t a : ℕ → ℝ) (x : ℝ → ι → Fin 3 → ℝ) : Prop :=
  ∀ k, IsIntegralCurveOn x (fun _ => field p (a k)) (Icc (t k) (t (k + 1)))

-- The set `C` of states with nonnegative entries and `S_i + I_i + R_i = 1` in every city.
def simplex (ι : Type*) : Set (ι → Fin 3 → ℝ) :=
  {x | ∀ i, (∀ c, 0 ≤ x i c) ∧ x i 0 + x i 1 + x i 2 = 1}

-- The disease-free state `S_i = 1`, `I_i = R_i = 0`.
def dfe : ι → Fin 3 → ℝ := fun _ => ![1, 0, 0]

/-! ### The next-generation matrix -/

-- The new infections `ℱ_i = a β_i S_i I_i + (1 - a) S_i ∑_j β_j p_ij I_j^eff` of the infected
-- compartments, as a function of the susceptible fractions `S` and infectious fractions `I`.
noncomputable def newInfections (p : Parameters ι) (a : ℝ) (S I : ι → ℝ) : ι → ℝ :=
  fun i => a * p.β i * S i * I i + (1 - a) * S i * dayForce p I i

-- The other transfers `𝒱_i = (γ + μ) I_i` out of the infected compartments.
def transfers (p : Parameters ι) (I : ι → ℝ) : ι → ℝ :=
  fun i => (p.γ + p.μ) * I i

-- The new-infection matrix `F = a diag(β) + (1 - a) P diag(β_j / P_j^eff) Pᵀ diag(n)`: the
-- Jacobian of `ℱ` in `I` at `S = 1`, `I = 0` (`hasFDerivAt_newInfections`).
noncomputable def newInfectionMatrix [DecidableEq ι] (p : Parameters ι) (a : ℝ) : Matrix ι ι ℝ :=
  a • diagonal p.β +
    (1 - a) • (p.P * diagonal (fun j => p.β j / effectivePopulation p j) * p.Pᵀ * diagonal p.n)

-- The transfer matrix `V = (γ + μ) 1`, the Jacobian of `𝒱` (`hasFDerivAt_transfers`).
def transferMatrix [DecidableEq ι] (p : Parameters ι) : Matrix ι ι ℝ :=
  (p.γ + p.μ) • 1

-- The reproduction number `R_0^i = β_i / (γ + μ)` of city `i` in isolation.
noncomputable def isolatedR0 (p : Parameters ι) (i : ι) : ℝ :=
  p.β i / (p.γ + p.μ)

-- City `c` is a capital whose residents stay at home, and the residents of every other city
-- work at home or in the capital.
def IsMetropolitan (p : Parameters ι) (c : ι) : Prop :=
  (∀ j, j ≠ c → p.P c j = 0) ∧ ∀ i, i ≠ c → ∀ j, j ≠ c → j ≠ i → p.P i j = 0

-- The diagonal part `d_i = a β_i + (1 - a) p_ii β_i (1 - δ_ic)` of `F` in a metropolitan area
-- with capital `c`.
noncomputable def metropolitanDiagonal [DecidableEq ι] (p : Parameters ι) (a : ℝ) (c : ι) (i : ι) :
    ℝ :=
  a * p.β i + (1 - a) * p.P i i * p.β i * (1 - if i = c then 1 else 0)

/-! ### Proofs -/

section Proofs

variable {p : Parameters ι}

-- Invariance of the simplex: the simplex as a polyhedron.

-- The entry `x i c` of a state, as a continuous linear functional.
private noncomputable def entryForm (i : ι) (c : Fin 3) : (ι → Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Fin 3 → ℝ) i)

omit [Fintype ι] in
private theorem entryForm_apply (i : ι) (c : Fin 3) (x : ι → Fin 3 → ℝ) :
    entryForm i c x = x i c :=
  rfl

-- The linear functionals cutting out `C`: minus each entry, the sum of the three entries of a
-- city, and minus that sum.
private noncomputable def simplexForm :
    ((ι × Fin 3) ⊕ ι ⊕ ι) → ((ι → Fin 3 → ℝ) →L[ℝ] ℝ)
  | .inl ic => -entryForm ic.1 ic.2
  | .inr (.inl i) => ∑ c : Fin 3, entryForm i c
  | .inr (.inr i) => -∑ c : Fin 3, entryForm i c

-- The bounds `0`, `1` and `-1` of these functionals on `C`.
private def simplexBound : ((ι × Fin 3) ⊕ ι ⊕ ι) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1

omit [Fintype ι] in
private theorem simplexForm_inl (i : ι) (c : Fin 3) (x : ι → Fin 3 → ℝ) :
    simplexForm (.inl (i, c)) x = -x i c := by
  simp [simplexForm, entryForm_apply]

omit [Fintype ι] in
private theorem simplexForm_inr_inl (i : ι) (x : ι → Fin 3 → ℝ) :
    simplexForm (.inr (.inl i)) x = x i 0 + x i 1 + x i 2 := by
  simp [simplexForm, entryForm_apply, Fin.sum_univ_three]

omit [Fintype ι] in
private theorem simplexForm_inr_inr (i : ι) (x : ι → Fin 3 → ℝ) :
    simplexForm (.inr (.inr i)) x = -(x i 0 + x i 1 + x i 2) := by
  simp [simplexForm, entryForm_apply, Fin.sum_univ_three]

private theorem simplex_eq_polyhedron :
    simplex ι = MathlibExt.Analysis.ODE.polyhedron simplexForm simplexBound := by
  ext x
  simp only [simplex, MathlibExt.Analysis.ODE.polyhedron, mem_ofPred_eq]
  constructor
  · rintro hx (⟨i, c⟩ | i | i)
    · rw [simplexForm_inl]
      simpa [simplexBound] using (hx i).1 c
    · rw [simplexForm_inr_inl, (hx i).2]
      simp [simplexBound]
    · rw [simplexForm_inr_inr, (hx i).2]
      simp [simplexBound]
  · intro hx i
    refine ⟨fun c => ?_, ?_⟩
    · have := hx (.inl (i, c))
      rw [simplexForm_inl] at this
      simpa [simplexBound] using this
    · have h1 := hx (.inr (.inl i))
      have h2 := hx (.inr (.inr i))
      rw [simplexForm_inr_inl] at h1
      rw [simplexForm_inr_inr] at h2
      simp only [simplexBound] at h1 h2
      linarith

-- The infectious fractions enter the daytime force of infection with nonnegative weights.
private theorem dayForce_nonneg (hp : p.IsAdmissible) {I : ι → ℝ} (hI : ∀ k, 0 ≤ I k)
    (i : ι) : 0 ≤ dayForce p I i := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp.β_nonneg j) (hp.P_nonneg i j))
    (div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun k _ => ?_))
  · exact mul_nonneg (mul_nonneg (hp.P_nonneg k j) (hI k)) (hp.n_pos k).le
  · exact mul_nonneg (hp.P_nonneg k j) (hp.n_pos k).le

-- The three components of the field in city `i` sum to `μ - μ (S_i + I_i + R_i)`.
private theorem field_sum (p : Parameters ι) (a : ℝ) (x : ι → Fin 3 → ℝ) (i : ι) :
    field p a x i 0 + field p a x i 1 + field p a x i 2 =
      p.μ - p.μ * (x i 0 + x i 1 + x i 2) := by
  simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

-- The field points into `C` on its faces, for a value of the switch in `[0, 1]`.
private theorem field_mem_faces (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ MathlibExt.Analysis.ODE.polyhedron simplexForm simplexBound, ∀ k,
      simplexForm k x = simplexBound k → simplexForm k (field p a x) ≤ 0 := by
  intro x hx k hk
  rw [← simplex_eq_polyhedron] at hx
  rcases k with ⟨i, c⟩ | i | i
  · rw [simplexForm_inl] at hk ⊢
    simp only [simplexBound, neg_eq_zero] at hk
    rw [neg_nonpos]
    have hS := (hx i).1 0
    have hI := (hx i).1 1
    have hR := (hx i).1 2
    fin_cases c
    · simp only [Fin.zero_eta] at hk
      simp only [Fin.zero_eta, field, Matrix.cons_val_zero, hk]
      simpa using hp.μ_nonneg
    · simp only [Fin.mk_one] at hk
      simp only [Fin.mk_one, field, Matrix.cons_val_one, hk]
      have hF := dayForce_nonneg hp (I := fun k => x k 1) (fun k => (hx k).1 1) i
      have : 0 ≤ (1 - a) * x i 0 * dayForce p (fun k => x k 1) i :=
        mul_nonneg (mul_nonneg (by linarith [ha.2]) hS) hF
      simpa using this
    · simp only [Fin.reduceFinMk] at hk
      simp only [Fin.reduceFinMk, field, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hk]
      simpa using mul_nonneg hp.γ_nonneg hI
  · rw [simplexForm_inr_inl, field_sum, (hx i).2]
    simp
  · rw [simplexForm_inr_inr, field_sum, (hx i).2]
    simp

-- The field is smooth, hence locally Lipschitz, for every value of the switch.
private theorem locallyLipschitz_field (p : Parameters ι) (a : ℝ) :
    LocallyLipschitz (field p a) := by
  refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun c => ?_
  have hco : ∀ (k : ι) (m : Fin 3), ContDiff ℝ 1 fun x : ι → Fin 3 → ℝ => x k m :=
    fun k m => contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) (i := k) (j := m)
  have hF : ContDiff ℝ 1 fun x : ι → Fin 3 → ℝ => dayForce p (fun k => x k 1) i := by
    simp only [dayForce, effectivePrevalence]
    refine ContDiff.sum fun j _ => ?_
    refine contDiff_const.mul (ContDiff.div_const (ContDiff.sum fun k _ => ?_) _)
    exact (contDiff_const.mul (hco k 1)).mul contDiff_const
  fin_cases c
  · simp only [Fin.zero_eta, field, Matrix.cons_val_zero]
    exact ((contDiff_const.sub ((contDiff_const.mul (hco i 0)).mul (hco i 1))).sub
      ((contDiff_const.mul (hco i 0)).mul hF)).sub (contDiff_const.mul (hco i 0))
  · simp only [Fin.mk_one, field, Matrix.cons_val_one]
    exact ((((contDiff_const.mul (hco i 0)).mul (hco i 1))).add
      ((contDiff_const.mul (hco i 0)).mul hF)).sub (contDiff_const.mul (hco i 1))
  · simp only [Fin.reduceFinMk, field, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (contDiff_const.mul (hco i 1)).sub (contDiff_const.mul (hco i 2))

-- **Positive invariance of `C`.** For nondecreasing switching times and values of the switch in
-- `[0, 1]`, a solution of the switched model that starts in `C` stays in `C` on every piece.
theorem mapsTo_simplex (hp : p.IsAdmissible) {t a : ℕ → ℝ} {x : ℝ → ι → Fin 3 → ℝ}
    (ht : Monotone t) (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1) (hx : IsSwitchedSolution p t a x)
    (h₀ : x (t 0) ∈ simplex ι) (k : ℕ) : MapsTo x (Icc (t k) (t (k + 1))) (simplex ι) := by
  have piece : ∀ m, x (t m) ∈ simplex ι → MapsTo x (Icc (t m) (t (m + 1))) (simplex ι) := by
    intro m hm
    rw [simplex_eq_polyhedron] at hm ⊢
    exact MathlibExt.Analysis.ODE.mapsTo_polyhedron (locallyLipschitz_field p (a m))
      (field_mem_faces hp (ha m)) (hx m) hm
  induction k with
  | zero => exact piece 0 h₀
  | succ k ih => exact piece (k + 1) (ih ⟨ht (Nat.le_succ k), le_rfl⟩)

-- The daytime force of infection vanishes when nobody is infectious.
private theorem dayForce_zero (p : Parameters ι) (i : ι) : dayForce p (fun _ => 0) i = 0 := by
  simp [dayForce, effectivePrevalence]

-- The disease-free state is an equilibrium, for every value of the switch.
theorem field_dfe (p : Parameters ι) (a : ℝ) : field p a dfe = 0 := by
  funext i c
  fin_cases c <;> simp [field, dayForce_zero, dfe]

-- The infected components of the field are `ℱ - 𝒱`.
theorem field_infected (p : Parameters ι) (a : ℝ) (x : ι → Fin 3 → ℝ) (i : ι) :
    field p a x i 1 =
      newInfections p a (fun j => x j 0) (fun j => x j 1) i - transfers p (fun j => x j 1) i := by
  simp [field, newInfections, transfers]

-- A city with no daytime population receives no commuter.
private theorem P_eq_zero_of_effectivePopulation_eq_zero (hp : p.IsAdmissible) {j : ι}
    (h : effectivePopulation p j = 0) (i : ι) : p.P i j = 0 := by
  have hnn : ∀ k ∈ (univ : Finset ι), 0 ≤ p.P k j * p.n k :=
    fun k _ => mul_nonneg (hp.P_nonneg k j) (hp.n_pos k).le
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h i (mem_univ i)
  exact (mul_eq_zero.1 this).resolve_right (hp.n_pos i).ne'

-- `p_ij (β_j / P_j^eff) P_j^eff = p_ij β_j`, also when `P_j^eff = 0`.
private theorem P_mul_div_mul (hp : p.IsAdmissible) (i j : ι) :
    p.P i j * (p.β j / effectivePopulation p j) * effectivePopulation p j = p.P i j * p.β j := by
  by_cases h : effectivePopulation p j = 0
  · simp [P_eq_zero_of_effectivePopulation_eq_zero hp h i]
  · field_simp

variable [DecidableEq ι]

-- The entries of `F`.
theorem newInfectionMatrix_apply (p : Parameters ι) (a : ℝ) (i l : ι) :
    newInfectionMatrix p a i l =
      (if i = l then a * p.β i else 0) +
        (1 - a) * ((∑ j, p.P i j * (p.β j / effectivePopulation p j) * p.P l j) * p.n l) := by
  simp only [newInfectionMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  split_ifs <;> ring

-- `F` is the Jacobian of `ℱ` in `I` at `S = 1`, `I = 0` (`ℱ` is linear in `I` at fixed `S`).
theorem hasFDerivAt_newInfections (p : Parameters ι) (a : ℝ) :
    HasFDerivAt (newInfections p a 1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p a))) 0 := by
  have h : newInfections p a 1 =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p a))) := by
    funext I i
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, mulVec, dotProduct,
      newInfectionMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, newInfections, dayForce,
      effectivePrevalence, Pi.one_apply, mul_one]
    congr 1
    simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

-- `V` is the Jacobian of `𝒱`, which is linear.
theorem hasFDerivAt_transfers (p : Parameters ι) :
    HasFDerivAt (transfers p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 := by
  have h : transfers p = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) := by
    funext I i
    simp [transfers, transferMatrix]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

-- `F` is entrywise nonnegative for `a ∈ [0, 1]`.
theorem newInfectionMatrix_nonneg (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (i l : ι) : 0 ≤ newInfectionMatrix p a i l := by
  rw [newInfectionMatrix_apply]
  refine add_nonneg ?_ (mul_nonneg (by linarith [ha.2]) (mul_nonneg (Finset.sum_nonneg
    fun j _ => mul_nonneg (mul_nonneg (hp.P_nonneg i j) (div_nonneg (hp.β_nonneg j)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hp.P_nonneg k j) (hp.n_pos k).le)))
      (hp.P_nonneg l j)) (hp.n_pos l).le))
  split_ifs
  · exact mul_nonneg ha.1 (hp.β_nonneg i)
  · exact le_rfl

-- `V⁻¹ = (γ + μ)⁻¹ 1`, so `F V⁻¹ = (γ + μ)⁻¹ F`.
theorem newInfectionMatrix_mul_inv (hp : p.IsAdmissible) (a : ℝ) :
    newInfectionMatrix p a * (transferMatrix p)⁻¹ = (p.γ + p.μ)⁻¹ • newInfectionMatrix p a := by
  have hinv : (transferMatrix p)⁻¹ = (p.γ + p.μ)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [transferMatrix, smul_mul_smul, mul_one, inv_mul_cancel₀ hp.γ_add_μ_pos.ne', one_smul]
  rw [hinv, Matrix.mul_smul, Matrix.mul_one]

-- `n_i F_il = n_l F_li`: `diag(n) F` is symmetric.
theorem n_mul_newInfectionMatrix (p : Parameters ι) (a : ℝ) (i l : ι) :
    p.n i * newInfectionMatrix p a i l = p.n l * newInfectionMatrix p a l i := by
  rw [newInfectionMatrix_apply, newInfectionMatrix_apply]
  by_cases h : i = l
  · subst h
    rfl
  · simp only [h, ↓reduceIte, Ne.symm h, zero_add]
    have hs : ∑ j, p.P i j * (p.β j / effectivePopulation p j) * p.P l j =
        ∑ j, p.P l j * (p.β j / effectivePopulation p j) * p.P i j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring

-- The row sums of `F`: `∑_l F_il = a β_i + (1 - a) ∑_k p_ik β_k`.
theorem sum_newInfectionMatrix (hp : p.IsAdmissible) (a : ℝ) (i : ι) :
    ∑ l, newInfectionMatrix p a i l = a * p.β i + (1 - a) * ∑ k, p.P i k * p.β k := by
  simp only [newInfectionMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ l, (∑ j, p.P i j * (p.β j / effectivePopulation p j) * p.P l j) * p.n l
      = ∑ j, p.P i j * (p.β j / effectivePopulation p j) * effectivePopulation p j := by
        simp only [Finset.sum_mul, effectivePopulation, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ k, p.P i k * p.β k := Finset.sum_congr rfl fun j _ => P_mul_div_mul hp i j

-- The `i`-th row sum of `F V⁻¹` is `a R_0^i + (1 - a) ∑_k p_ik R_0^k`.
theorem sum_newInfectionMatrix_mul_inv (hp : p.IsAdmissible) (a : ℝ) (i : ι) :
    ∑ l, (newInfectionMatrix p a * (transferMatrix p)⁻¹) i l =
      a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k := by
  rw [newInfectionMatrix_mul_inv hp]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_newInfectionMatrix hp,
    isolatedR0]
  have h : ∑ k, p.P i k * (p.β k / (p.γ + p.μ)) = (p.γ + p.μ)⁻¹ * ∑ k, p.P i k * p.β k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

-- `F V⁻¹` is entrywise nonnegative for `a ∈ [0, 1]`.
theorem newInfectionMatrix_mul_inv_nonneg (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (i l : ι) : 0 ≤ (newInfectionMatrix p a * (transferMatrix p)⁻¹) i l := by
  rw [newInfectionMatrix_mul_inv hp]
  exact mul_nonneg (inv_nonneg.2 hp.γ_add_μ_pos.le) (newInfectionMatrix_nonneg hp ha i l)

-- `F V⁻¹` is positively symmetrizable, with the weights `n`: `diag(n) F V⁻¹` is symmetric.
theorem isPosSymmetrizable_newInfectionMatrix_mul_inv (hp : p.IsAdmissible) (a : ℝ) :
    Matrix.IsPosSymmetrizable (newInfectionMatrix p a * (transferMatrix p)⁻¹) := by
  refine isPosSymmetrizable_iff.2 ⟨p.n, hp.n_pos, IsSymm.ext fun i l => ?_⟩
  rw [diagonal_mul, diagonal_mul, newInfectionMatrix_mul_inv hp]
  simp only [Matrix.smul_apply, smul_eq_mul]
  linear_combination (p.γ + p.μ)⁻¹ * n_mul_newInfectionMatrix p a l i

-- Every complex eigenvalue of `F V⁻¹` is real.
theorem im_eq_zero_of_mem_spectrum (hp : p.IsAdmissible) (a : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((newInfectionMatrix p a * (transferMatrix p)⁻¹).map (algebraMap ℝ ℂ))) :
    z.im = 0 :=
  (isPosSymmetrizable_newInfectionMatrix_mul_inv hp a).im_eq_zero_of_mem_spectrum hz

omit [DecidableEq ι] in
-- The reproduction numbers of the isolated cities are nonnegative.
private theorem isolatedR0_nonneg (hp : p.IsAdmissible) (i : ι) : 0 ≤ isolatedR0 p i :=
  div_nonneg (hp.β_nonneg i) hp.γ_add_μ_pos.le

omit [DecidableEq ι] in
-- The average `a R_0^i + (1 - a) ∑_k p_ik R_0^k` lies between the least and the largest `R_0^k`.
private theorem average_mem [Nonempty ι] (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (i : ι) :
    univ.inf' univ_nonempty (isolatedR0 p) ≤
        a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k ∧
      a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k ≤
        univ.sup' univ_nonempty (isolatedR0 p) := by
  set m := univ.inf' univ_nonempty (isolatedR0 p)
  set M := univ.sup' univ_nonempty (isolatedR0 p)
  have hm : ∀ k, m ≤ isolatedR0 p k := fun k => Finset.inf'_le _ (mem_univ k)
  have hM : ∀ k, isolatedR0 p k ≤ M := fun k => Finset.le_sup' _ (mem_univ k)
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  have hlo : m ≤ ∑ k, p.P i k * isolatedR0 p k := by
    calc m = ∑ k, p.P i k * m := by rw [← Finset.sum_mul, hp.P_rowSum i, one_mul]
      _ ≤ ∑ k, p.P i k * isolatedR0 p k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hm k) (hp.P_nonneg i k)
  have hhi : ∑ k, p.P i k * isolatedR0 p k ≤ M := by
    calc ∑ k, p.P i k * isolatedR0 p k ≤ ∑ k, p.P i k * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (hp.P_nonneg i k)
      _ = M := by rw [← Finset.sum_mul, hp.P_rowSum i, one_mul]
  constructor
  · nlinarith [hm i, mul_le_mul_of_nonneg_left (hm i) ha.1, mul_le_mul_of_nonneg_left hlo h1a]
  · nlinarith [hM i, mul_le_mul_of_nonneg_left (hM i) ha.1, mul_le_mul_of_nonneg_left hhi h1a]

-- `R₀` is the real number of the spectral radius of `F V⁻¹`, which is finite.
private theorem R0_eq_toReal (p : Parameters ι) (a : ℝ) :
    NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) =
      (spectralRadius ℂ
        ((newInfectionMatrix p a * (transferMatrix p)⁻¹).map (algebraMap ℝ ℂ))).toReal :=
  rfl

-- **Theorem 2.1.** `R₀` lies between the least and the largest row sum of `F V⁻¹`.
theorem R0_mem_Icc [Nonempty ι] (hp : p.IsAdmissible) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    univ.inf' univ_nonempty
          (fun i => a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k) ≤
        NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ≤
        univ.sup' univ_nonempty
          (fun i => a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k) := by
  have hK := newInfectionMatrix_mul_inv_nonneg hp ha
  have hrow : (fun i => ∑ l, (newInfectionMatrix p a * (transferMatrix p)⁻¹) i l) =
      fun i => a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k :=
    funext (sum_newInfectionMatrix_mul_inv hp a)
  have hlo := Matrix.ofReal_inf'_rowSum_le_spectralRadius hK
  have hhi := Matrix.spectralRadius_le_ofReal_sup'_rowSum hK
  rw [hrow] at hlo hhi
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsup : 0 ≤ univ.sup' univ_nonempty
      (fun i => a * isolatedR0 p i + (1 - a) * ∑ k, p.P i k * isolatedR0 p k) :=
    ((Finset.le_inf' _ _ fun k _ => isolatedR0_nonneg hp k).trans
      (average_mem hp ha i₀).1).trans (Finset.le_sup' (fun i => a * isolatedR0 p i +
        (1 - a) * ∑ k, p.P i k * isolatedR0 p k) (mem_univ i₀))
  rw [R0_eq_toReal]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal hne).1 hlo, ENNReal.toReal_le_of_le_ofReal hsup hhi⟩

-- **Corollary 2.1.** `R₀` lies between the least and the largest `R_0^i`.
theorem R0_mem_Icc_isolatedR0 [Nonempty ι] (hp : p.IsAdmissible) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    univ.inf' univ_nonempty (isolatedR0 p) ≤
        NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ≤
        univ.sup' univ_nonempty (isolatedR0 p) := by
  obtain ⟨h1, h2⟩ := R0_mem_Icc hp ha
  exact ⟨(Finset.le_inf' _ _ fun i _ => (average_mem hp ha i).1).trans h1,
    h2.trans (Finset.sup'_le _ _ fun i _ => (average_mem hp ha i).2)⟩

/-! ### The metropolitan area -/

omit [Fintype ι] [DecidableEq ι] in
-- In a metropolitan area with capital `c`, `p_ij = 0` unless `j = c` or `j = i`.
private theorem IsMetropolitan.P_eq_zero {c : ι} (h : IsMetropolitan p c) {i j : ι}
    (hjc : j ≠ c) (hji : j ≠ i) : p.P i j = 0 := by
  by_cases hic : i = c
  · subst hic
    exact h.1 j hjc
  · exact h.2 i hic j hjc hji

omit [DecidableEq ι] in
-- In a metropolitan area with capital `c`, `P_i^eff = p_ii n_i` for `i ≠ c`.
private theorem effectivePopulation_eq_of_isMetropolitan {c : ι} (h : IsMetropolitan p c) {i : ι}
    (hic : i ≠ c) : effectivePopulation p i = p.P i i * p.n i := by
  unfold effectivePopulation
  rw [Finset.sum_eq_single i (fun k _ hki => by rw [h.P_eq_zero hic (Ne.symm hki), zero_mul])
    (by simp)]

-- The diagonal part of `F` is nonnegative.
private theorem metropolitanDiagonal_nonneg (hp : p.IsAdmissible) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (c i : ι) : 0 ≤ metropolitanDiagonal p a c i := by
  unfold metropolitanDiagonal
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  have hδ : 0 ≤ 1 - (if i = c then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  exact add_nonneg (mul_nonneg ha.1 (hp.β_nonneg i))
    (mul_nonneg (mul_nonneg (mul_nonneg h1a (hp.P_nonneg i i)) (hp.β_nonneg i)) hδ)

-- **The metropolitan splitting.** In a metropolitan area with capital `c`,
-- `F = diag(d) + (1 - a) (β_c / P_c^eff) u (n ⊙ u)ᵀ` with `u_i = p_ic`.
theorem newInfectionMatrix_eq_of_isMetropolitan (hp : p.IsAdmissible) {c : ι}
    (h : IsMetropolitan p c) (a : ℝ) :
    newInfectionMatrix p a = diagonal (metropolitanDiagonal p a c) +
      ((1 - a) * (p.β c / effectivePopulation p c)) •
        vecMulVec (fun i => p.P i c) (fun i => p.n i * p.P i c) := by
  ext i l
  rw [newInfectionMatrix_apply]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, metropolitanDiagonal]
  rw [← Finset.add_sum_erase _ _ (mem_univ c)]
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte]
    by_cases hic : i = c
    · subst hic
      have hrest : ∑ j ∈ univ.erase i, p.P i j * (p.β j / effectivePopulation p j) * p.P i j = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [h.1 j (Finset.ne_of_mem_erase hj), zero_mul, zero_mul]
      rw [hrest]
      simp only [↓reduceIte]
      ring
    · have hrest : ∑ j ∈ univ.erase c, p.P i j * (p.β j / effectivePopulation p j) * p.P i j =
          p.P i i * (p.β i / effectivePopulation p i) * p.P i i := by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_erase.2 ⟨hic, mem_univ i⟩)
          fun j hj hji => ?_
        rw [h.P_eq_zero (Finset.ne_of_mem_erase hj) hji, zero_mul, zero_mul]
      rw [hrest, effectivePopulation_eq_of_isMetropolitan h hic]
      simp only [hic, ↓reduceIte, sub_zero, mul_one]
      have hn := (hp.n_pos i).ne'
      by_cases hP : p.P i i = 0
      · simp only [hP, zero_mul, mul_zero, add_zero]
        ring
      · field_simp
        ring
  · have hrest : ∑ j ∈ univ.erase c, p.P i j * (p.β j / effectivePopulation p j) * p.P l j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjc := Finset.ne_of_mem_erase hj
        by_cases hji : j = i
        · subst hji
          rw [h.P_eq_zero hjc hil, mul_zero]
        · rw [h.P_eq_zero hjc hji, zero_mul, zero_mul]
    rw [hrest]
    simp only [hil, ↓reduceIte, zero_add, add_zero]
    ring

-- **Theorem 2.2.** In a metropolitan area with capital `c`, with `ξ = max_i d_i`,
-- `ξ / (γ + μ) ≤ R₀ ≤ (ξ + (1 - a) (β_c / P_c^eff) ∑_i n_i p_ic²) / (γ + μ)`.
theorem R0_mem_Icc_of_isMetropolitan [Nonempty ι] (hp : p.IsAdmissible) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) {c : ι} (h : IsMetropolitan p c) :
    univ.sup' univ_nonempty (metropolitanDiagonal p a c) / (p.γ + p.μ) ≤
        NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p a) (transferMatrix p) ≤
        (univ.sup' univ_nonempty (metropolitanDiagonal p a c) +
          (1 - a) * (p.β c / effectivePopulation p c) * ∑ i, p.n i * p.P i c ^ 2) /
            (p.γ + p.μ) := by
  set ξ := univ.sup' univ_nonempty (metropolitanDiagonal p a c)
  set g := p.γ + p.μ
  have hg : 0 < g := hp.γ_add_μ_pos
  set coef := (1 - a) * (p.β c / effectivePopulation p c)
  have hcoef : 0 ≤ coef := mul_nonneg (by linarith [ha.2]) (div_nonneg (hp.β_nonneg c)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hp.P_nonneg k c) (hp.n_pos k).le))
  have hd := metropolitanDiagonal_nonneg hp ha c
  have hK := newInfectionMatrix_mul_inv_nonneg hp ha
  have hKeq : newInfectionMatrix p a * (transferMatrix p)⁻¹ =
      diagonal (fun i => g⁻¹ * metropolitanDiagonal p a c i) +
        (g⁻¹ * coef) • vecMulVec (fun i => p.P i c) (fun i => p.n i * p.P i c) := by
    rw [newInfectionMatrix_mul_inv hp, newInfectionMatrix_eq_of_isMetropolitan hp h]
    ext i l
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  set K := newInfectionMatrix p a * (transferMatrix p)⁻¹
  -- the upper bound
  have hup := Matrix.spectralRadius_diagonal_add_smul_vecMulVec_le (w := p.n)
    (d := fun i => g⁻¹ * metropolitanDiagonal p a c i) (u := fun i => p.P i c)
    (c := g⁻¹ * coef) (D := ξ / g) hp.n_pos (mul_nonneg (inv_nonneg.2 hg.le) hcoef) fun i => by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hg.le) (hd i)), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ (mem_univ i)) (inv_nonneg.2 hg.le)
  rw [← hKeq] at hup
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  -- the lower bound, from the diagonal entry of `K` at a city where `d` is largest
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := ι))
    (metropolitanDiagonal p a c)
  have hdiag : ξ / g ≤ K i₀ i₀ := by
    rw [hKeq]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    rw [show ξ = metropolitanDiagonal p a c i₀ from hi₀, div_eq_inv_mul]
    have : 0 ≤ g⁻¹ * coef * (p.P i₀ c * (p.n i₀ * p.P i₀ c)) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hg.le) hcoef)
        (mul_nonneg (hp.P_nonneg i₀ c) (mul_nonneg (hp.n_pos i₀).le (hp.P_nonneg i₀ c)))
    linarith
  have hlow := Matrix.ofReal_diag_le_spectralRadius_of_nonneg hK i₀
  rw [R0_eq_toReal]
  refine ⟨hdiag.trans ((ENNReal.ofReal_le_iff_le_toReal hne).1 hlow), ?_⟩
  have hnn : 0 ≤ ξ / g + g⁻¹ * coef * ∑ i, p.n i * p.P i c ^ 2 :=
    add_nonneg (div_nonneg ((hd i₀).trans (Finset.le_sup' _ (mem_univ i₀))) hg.le)
      (mul_nonneg (mul_nonneg (inv_nonneg.2 hg.le) hcoef)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hp.n_pos i).le (sq_nonneg _)))
  calc (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal
      ≤ ξ / g + g⁻¹ * coef * ∑ i, p.n i * p.P i c ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal hnn hup
    _ = (ξ + coef * ∑ i, p.n i * p.P i c ^ 2) / g := by
        field_simp

end Proofs

/-! ### The main theorem -/

/-- **Invariance, next-generation matrix and reproduction-number bounds of the day–night commuting
metapopulation SIR model.** Let the set `ι` of cities be finite and nonempty, let the parameters
`p` satisfy the standing hypotheses (`Parameters.IsAdmissible`: populations `n_i > 0`, a
row-stochastic commuting matrix `P = (p_ij)`, `β_i, γ, μ ≥ 0` and `γ + μ > 0`), and let
`α ∈ [0, 1]` be the fraction of time spent at home.
Write `P_j^eff = ∑_k p_kj n_k` and `I_j^eff = (∑_k p_kj I_k n_k) / P_j^eff` for the effective
daytime population and prevalence of city `j` (with `x / 0 = 0`), `R_0^i = β_i / (γ + μ)` for the
reproduction number of city `i` in isolation, `C` for the set of states whose entries are
nonnegative with `S_i + I_i + R_i = 1` in every city, and `x₀` for the disease-free state
`S_i = 1`, `I_i = R_i = 0`. With the infectious fractions `I = (I_i)` as infected compartments,
write `ℱ_i(S, I) = α β_i S_i I_i + (1 - α) S_i ∑_j β_j p_ij I_j^eff` for the new infections,
`𝒱_i(I) = (γ + μ) I_i` for the other transfers,
`F = α diag(β) + (1 - α) P diag(β_j / P_j^eff) Pᵀ diag(n)`, `V = (γ + μ) 1`, and
`R₀ = ρ(F V⁻¹)` (`NextGenerationMatrix.R0`) for the basic reproduction number. Then:

1. `C` is positively invariant: for nondecreasing switching times `t k` and values `a k ∈ [0, 1]`
   of the switch, every solution `x` of the switched model (`IsSwitchedSolution`) with
   `x (t 0) ∈ C` lies in `C` at every time of every interval `[t k, t (k + 1)]`;
2. `x₀` is an equilibrium of `field p a` for every value `a` of the switch;
3. for every value `a` of the switch, the infected components of `field p a` are `ℱ - 𝒱`, with
   `a` in place of `α` in `ℱ`;
4. `F` is the derivative of `I ↦ ℱ(1, I)` at `I = 0`, and `V` that of `𝒱`;
5. `F` is entrywise nonnegative and `V` is a nonsingular M-matrix;
6. `F V⁻¹ = (γ + μ)⁻¹ F`;
7. `F V⁻¹` is positively symmetrizable (`Matrix.IsPosSymmetrizable`: some `w` with positive
   entries has `w_i (F V⁻¹)_il = w_l (F V⁻¹)_li` for all `i` and `l`), and every complex eigenvalue
   of `F V⁻¹` is real;
8. the `i`-th row sum of `F V⁻¹` is `α R_0^i + (1 - α) ∑_k p_ik R_0^k`;
9. `min_i [α R_0^i + (1 - α) ∑_k p_ik R_0^k] ≤ R₀ ≤ max_i [α R_0^i + (1 - α) ∑_k p_ik R_0^k]`;
10. `min_i R_0^i ≤ R₀ ≤ max_i R_0^i`;
11. if city `c` is a capital whose residents stay at home (`p_cj = 0` for `j ≠ c`) and the
    residents of every other city `i` work at home or in the capital (`p_ij = 0` for
    `j ∉ {i, c}`), then `F = diag(d) + (1 - α) (β_c / P_c^eff) u (n ⊙ u)ᵀ`, where `u_i = p_ic`
    and `d_i = α β_i + (1 - α) p_ii β_i (1 - δ_ic)`, and, with `ξ = max_i d_i`,
    `ξ / (γ + μ) ≤ R₀ ≤ (ξ + (1 - α) (β_c / P_c^eff) ∑_i n_i p_ic²) / (γ + μ)`.

Source: M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222: Proposition B.1
(item 1), Appendix A (item 5), Appendix A.1 (items 2 to 4 and 6, and the splitting (A.3) of
item 11), Lemma A.1 (item 7), the proof of Theorem 2.1 (item 8), Theorem 2.1 (item 9),
Corollary 2.1 (item 10), and Theorem 2.2 under Assumption 2.1 (item 11, with the capital as
city 1). -/
theorem reproduction_number_bounds [DecidableEq ι] [Nonempty ι] {p : Parameters ι}
    (hp : p.IsAdmissible) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ (t a : ℕ → ℝ) (x : ℝ → ι → Fin 3 → ℝ), Monotone t → (∀ k, a k ∈ Icc (0 : ℝ) 1) →
        IsSwitchedSolution p t a x → x (t 0) ∈ simplex ι →
          ∀ k, ∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ simplex ι) ∧
      (∀ a, field p a dfe = 0) ∧
      (∀ a x i, field p a x i 1 =
        newInfections p a (fun j => x j 0) (fun j => x j 1) i - transfers p (fun j => x j 1) i) ∧
      HasFDerivAt (newInfections p α 1)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (newInfectionMatrix p α))) 0 ∧
      HasFDerivAt (transfers p)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (transferMatrix p))) 0 ∧
      (∀ i l, 0 ≤ newInfectionMatrix p α i l) ∧ (transferMatrix p).IsNonsingularMMatrix ∧
      newInfectionMatrix p α * (transferMatrix p)⁻¹ = (p.γ + p.μ)⁻¹ • newInfectionMatrix p α ∧
      Matrix.IsPosSymmetrizable (newInfectionMatrix p α * (transferMatrix p)⁻¹) ∧
      (∀ z ∈ spectrum ℂ ((newInfectionMatrix p α * (transferMatrix p)⁻¹).map (algebraMap ℝ ℂ)),
        z.im = 0) ∧
      (∀ i, ∑ l, (newInfectionMatrix p α * (transferMatrix p)⁻¹) i l =
        α * isolatedR0 p i + (1 - α) * ∑ k, p.P i k * isolatedR0 p k) ∧
      univ.inf' univ_nonempty
          (fun i => α * isolatedR0 p i + (1 - α) * ∑ k, p.P i k * isolatedR0 p k) ≤
        NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ≤
        univ.sup' univ_nonempty
          (fun i => α * isolatedR0 p i + (1 - α) * ∑ k, p.P i k * isolatedR0 p k) ∧
      univ.inf' univ_nonempty (isolatedR0 p) ≤
        NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ≤
        univ.sup' univ_nonempty (isolatedR0 p) ∧
      ∀ c, IsMetropolitan p c →
        newInfectionMatrix p α = diagonal (metropolitanDiagonal p α c) +
            ((1 - α) * (p.β c / effectivePopulation p c)) •
              vecMulVec (fun i => p.P i c) (fun i => p.n i * p.P i c) ∧
          univ.sup' univ_nonempty (metropolitanDiagonal p α c) / (p.γ + p.μ) ≤
            NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ∧
          NextGenerationMatrix.R0 (newInfectionMatrix p α) (transferMatrix p) ≤
            (univ.sup' univ_nonempty (metropolitanDiagonal p α c) +
              (1 - α) * (p.β c / effectivePopulation p c) * ∑ i, p.n i * p.P i c ^ 2) /
                (p.γ + p.μ) := by
  obtain ⟨h9, h10⟩ := R0_mem_Icc hp hα
  obtain ⟨h11, h12⟩ := R0_mem_Icc_isolatedR0 hp hα
  refine ⟨fun t a x ht ha hx h₀ k => mapsTo_simplex hp ht ha hx h₀ k, field_dfe p,
    field_infected p, hasFDerivAt_newInfections p α, hasFDerivAt_transfers p,
    newInfectionMatrix_nonneg hp hα, isNonsingularMMatrix_smul_one hp.γ_add_μ_pos,
    newInfectionMatrix_mul_inv hp α, isPosSymmetrizable_newInfectionMatrix_mul_inv hp α,
    fun z hz => im_eq_zero_of_mem_spectrum hp α hz,
    sum_newInfectionMatrix_mul_inv hp α, h9, h10, h11, h12, fun c hc => ?_⟩
  obtain ⟨h13, h14⟩ := R0_mem_Icc_of_isMetropolitan hp hα hc
  exact ⟨newInfectionMatrix_eq_of_isMetropolitan hp hc α, h13, h14⟩

end Domains.Biology.Epidemiology.CommutingMetapopulationSIR
