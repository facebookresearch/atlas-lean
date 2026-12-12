/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Inv


/-!
# Demographic redundancy in SIR-type models

Population normalization, demographic projection, and representative models with identical
fraction fields and solution sets.

Source: Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic
SIR Models", Fractal and Fractional 7 (2023), 313, Sections 2–4,
https://doi.org/10.3390/fractalfract7040313; arXiv:2302.04223, Sections 2–4,
https://doi.org/10.48550/arXiv.2302.04223.
-/

@[expose] public section

namespace WantedExt.Biology.DemographicRedundancyWanted

/-- Compartment abundances or fractions indexed by `Fin n`. -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- Total abundance. -/
noncomputable def population {n : ℕ} (Y : State n) : ℝ := ∑ i, Y i

/-- Nonnegative abundances with strictly positive total population. -/
def PopulationState {n : ℕ} (Y : State n) : Prop :=
  (∀ i, 0 ≤ Y i) ∧ 0 < population Y

/-- Population fractions; normalization is used only at positive total population. -/
noncomputable def fractions {n : ℕ} (Y : State n) : State n :=
  fun i => Y i / population Y

/-- Nill's tensor (Section 2, Lemma 1):
`Q^i_{jk}(ν) = (δ_ij * (ν k - ν j) + δ_ik * (ν j - ν k)) / 2` with Kronecker deltas `δ_ij`; it is
symmetric in `j, k`. -/
noncomputable def correctionTensor {n : ℕ} (ν : State n) (i j k : Fin n) : ℝ :=
  ((if i = j then ν k - ν j else 0) + (if i = k then ν j - ν k else 0)) / 2

/-- `Q_i(Y) = ∑ j, ∑ k, Q^i_{jk}(ν) * Y j * Y k`, which equals
`Y i * (∑ k, ν k * Y k - ν i * ∑ k, Y k)` (Nill, Lemma 1). -/
noncomputable def correction {n : ℕ} (ν Y : State n) : State n :=
  fun i => ∑ j, ∑ k, correctionTensor ν i j k * Y j * Y k

/-- `F i = V(Y) i - ν i * Y i - Q_i(Y) / N(Y)` with `N(Y) = ∑ k, Y k`; when
`∑ i, V(Y) i = ∑ i, ν i * Y i`, this is `V - (N'/N) • Y`, the projection of `V` onto the leaves of
constant population (Nill, Section 2, eq. (2)). -/
noncomputable def projectedField {n : ℕ} (ν : State n) (V : State n → State n)
    (Y : State n) : State n :=
  fun i => V Y i - ν i * Y i - correction ν Y i / population Y

/-- Velocity of population fractions computed by differentiating `Y_i / N`. -/
noncomputable def normalizedVelocity {n : ℕ} (V : State n → State n)
    (Y : State n) : State n :=
  fun i => (V Y i - Y i * population (V Y) / population Y) / population Y

/-- For all `n`, `ν : ℝⁿ` and `V : ℝⁿ → ℝⁿ` with `∑ i, V(Y) i = ∑ i, ν i * Y i` at every `Y ≥ 0`
with `N(Y) = ∑ i, Y i > 0`: at each such `Y`, `(∑ j, ν j * Y j) / N * Y i = ν i * Y i + Q_i(Y) / N`,
the projected field `F` has `∑ i, F i = 0`, and the fraction velocity equals `F(Y) / N`; along any
curve with `Y' = V(Y)` at a time where `Y ≥ 0` and `N > 0`, `(Y i / N)' = F_i(Y) / N`; and if
`V(c • Y) = c • V(Y)` for all `c > 0` on that cone, then `F(c • Y) = c • F(Y)`, the fraction
velocity equals `F(Y / N)`, and `(Y i / N)' = F_i(Y / N)`. -/
def ProjectionLaw : Prop :=
  ∀ (n : ℕ) (ν : State n) (V : State n → State n),
    (∀ Y, PopulationState Y → population (V Y) = ∑ i, ν i * Y i) →
    (∀ Y, PopulationState Y →
      (∀ i, (∑ j, ν j * Y j) / population Y * Y i =
        ν i * Y i + correction ν Y i / population Y) ∧
      population (projectedField ν V Y) = 0 ∧
      normalizedVelocity V Y = fun i => projectedField ν V Y i / population Y) ∧
    (∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
      ∀ i, HasDerivAt (fun s => fractions (Y s) i)
        (projectedField ν V (Y t) i / population (Y t)) t) ∧
    ((∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        V (fun i => c * Y i) = fun i => c * V Y i) →
      (∀ (c : ℝ), 0 < c → ∀ Y, PopulationState Y →
        projectedField ν V (fun i => c * Y i) =
          fun i => c * projectedField ν V Y i) ∧
      (∀ Y, PopulationState Y → normalizedVelocity V Y =
        projectedField ν V (fractions Y)) ∧
      ∀ (Y : ℝ → State n) (t : ℝ), PopulationState (Y t) →
        (∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) →
        ∀ i, HasDerivAt (fun s => fractions (Y s) i)
          (projectedField ν V (fractions (Y t)) i) t)

/-- Two-compartment mass-action incidence without births or deaths. -/
noncomputable def massAction (β : ℝ) (Y : State 2) : State 2 :=
  ![-β * Y 0 * Y 1, β * Y 0 * Y 1]

/-- The statement that, for `V = massAction β`: every solution of `Y' = V(Y)` on all of `ℝ` keeps
`N = Y 0 + Y 1` constant; and at a time with `β ≠ 0`, `Y ≥ 0`, `N > 0`, `N ≠ 1` and `Y 0 * Y 1 ≠ 0`,
the projected field with `ν = 0` equals `V`, `(Y 0 / N)' = -β * N * y 0 * y 1` for `y = Y / N`, and
this differs from `V(y) 0 = -β * y 0 * y 1`. -/
def MassActionLaw : Prop :=
  (∀ (β : ℝ) (Y : ℝ → State 2),
    (∀ t i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)) ∧
  ∀ (β : ℝ) (Y : ℝ → State 2) (t : ℝ),
    β ≠ 0 → PopulationState (Y t) → population (Y t) ≠ 1 → Y t 0 * Y t 1 ≠ 0 →
    (∀ i, HasDerivAt (fun s => Y s i) (massAction β (Y t) i) t) →
    projectedField 0 (massAction β) (Y t) = massAction β (Y t) ∧
    HasDerivAt (fun s => fractions (Y s) 0)
      (-β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1) t ∧
    -β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1 ≠
      massAction β (fractions (Y t)) 0

/-- Parameters of Nill's master model. Susceptibles have indices `0,1`, infecteds index `2`.
`α, β, γ` are switching, transmission, recovery; `δ, μ` are birth and death rates;
`q` allocates susceptible births and `pI` is the infected-birth fraction. -/
structure Params where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ
  δ : State 3
  μ : State 3
  q : Fin 2 → ℝ
  pI : ℝ

/-- Nonnegative rates and birth-allocation probabilities. Shifted transmission is unrestricted. -/
def Params.Admissible (p : Params) : Prop :=
  (∀ i, 0 ≤ p.α i ∧ 0 ≤ p.β i ∧ 0 ≤ p.γ i ∧ 0 ≤ p.q i) ∧
  (∀ i, 0 ≤ p.δ i ∧ 0 ≤ p.μ i) ∧ p.q 0 + p.q 1 = 1 ∧ 0 ≤ p.pI ∧ p.pI ≤ 1

/-- Net per-capita demographic growth. -/
noncomputable def Params.netGrowth (p : Params) : State 3 := fun i => p.δ i - p.μ i

/-- `netGrowth 0 - netGrowth 2 = (δ 0 - μ 0) - (δ 2 - μ 2)`, Nill's `Δν_I` (Proposition 1); it is
the excess mortality `μ 2 - μ 0` of infecteds when `δ 0 = δ 2`. -/
noncomputable def Params.excessMortality (p : Params) : ℝ := p.netGrowth 0 - p.netGrowth 2

/-- Nill's master model (Section 3, eqs (7)–(9)): for `N = Y 0 + Y 1 + Y 2 > 0` and
`B = δ 0 * Y 0 + δ 1 * Y 1 + (1 - pI) * δ 2 * Y 2`,
`Y 0' = q 0 * B - (μ 0 + α 0 + β 0 * Y 2 / N) * Y 0 + α 1 * Y 1 + γ 0 * Y 2`,
`Y 1' = q 1 * B - (μ 1 + α 1 + β 1 * Y 2 / N) * Y 1 + α 0 * Y 0 + γ 1 * Y 2`,
`Y 2' = (β 0 * Y 0 / N + β 1 * Y 1 / N - γ 0 - γ 1 - μ 2 + pI * δ 2) * Y 2`. -/
noncomputable def Params.field (p : Params) (Y : State 3) : State 3 :=
  let B := p.δ 0 * Y 0 + p.δ 1 * Y 1 + (1 - p.pI) * p.δ 2 * Y 2
  ![p.q 0 * B - p.μ 0 * Y 0 - p.α 0 * Y 0 + p.α 1 * Y 1 + p.γ 0 * Y 2
      - p.β 0 * Y 0 * Y 2 / population Y,
    p.q 1 * B - p.μ 1 * Y 1 + p.α 0 * Y 0 - p.α 1 * Y 1 + p.γ 1 * Y 2
      - p.β 1 * Y 1 * Y 2 / population Y,
    (p.β 0 * Y 0 + p.β 1 * Y 1) * Y 2 / population Y
      - (p.γ 0 + p.γ 1) * Y 2 + (p.pI * p.δ 2 - p.μ 2) * Y 2]

/-- Parameters remaining after demographic rates are absorbed. -/
structure ReducedParams where
  α : Fin 2 → ℝ
  β : Fin 2 → ℝ
  γ : Fin 2 → ℝ

/-- `α~ = (α 0 + q 1 * δ 0, α 1 + q 0 * δ 1)`, `β~ i = β i + netGrowth 2 - netGrowth 0`,
`γ~ i = γ i + q i * (1 - pI) * δ 2`: Nill's eq. (12) with the first susceptible class's net growth
in both transmission shifts, so equal to eq. (12) when `netGrowth 0 = netGrowth 1`. -/
noncomputable def Params.shifted (p : Params) : ReducedParams :=
  { α := ![p.α 0 + p.q 1 * p.δ 0, p.α 1 + p.q 0 * p.δ 1]
    β := fun i => p.β i + p.netGrowth 2 - p.netGrowth 0
    γ := fun i => p.γ i + p.q i * (1 - p.pI) * p.δ 2 }

/-- Nill's normalized system (14), for real coefficients of either sign:
`x 0' = -α 0 * x 0 + α 1 * x 1 + γ 0 * x 2 - β 0 * x 0 * x 2`,
`x 1' = α 0 * x 0 - α 1 * x 1 + γ 1 * x 2 - β 1 * x 1 * x 2`,
`x 2' = (β 0 * x 0 + β 1 * x 1 - γ 0 - γ 1) * x 2`. -/
noncomputable def ReducedParams.field (a : ReducedParams) (x : State 3) : State 3 :=
  ![-a.α 0 * x 0 + a.α 1 * x 1 + a.γ 0 * x 2 - a.β 0 * x 0 * x 2,
    a.α 0 * x 0 - a.α 1 * x 1 + a.γ 1 * x 2 - a.β 1 * x 1 * x 2,
    (a.β 0 * x 0 + a.β 1 * x 1) * x 2 - (a.γ 0 + a.γ 1) * x 2]

/-- The population-fraction simplex, including its boundary. -/
def Simplex (x : State 3) : Prop := (∀ i, 0 ≤ x i) ∧ population x = 1

/-- A simplex-valued fraction curve solving the normalized master model on a time set. -/
def IsFractionSolution (p : Params) (J : Set ℝ) (x : ℝ → State 3) : Prop :=
  ∀ t ∈ J, Simplex (x t) ∧
    ∀ i, HasDerivAt (fun s => x s i) (normalizedVelocity p.field (x t) i) t

/-- Identity isomorphism of fractional dynamics: equal simplex fields and equal solution sets.
No equivalence of abundance trajectories is asserted. -/
def EquivalentFractionalDynamics (p r : Params) : Prop :=
  (∀ x, Simplex x → normalizedVelocity p.field x = normalizedVelocity r.field x) ∧
  ∀ (J : Set ℝ) (x : ℝ → State 3), IsFractionSolution p J x ↔ IsFractionSolution r J x

/-- Population is constant along every abundance solution defined on the whole real line. -/
def ConstantPopulation (p : Params) : Prop :=
  ∀ (Y : ℝ → State 3),
    (∀ t i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
    ∀ t, population (Y t) = population (Y 0)

/-- `r` represents `p` as an SI(R)S model with infected excess mortality `d`: `r` is admissible, has
no births (`δ = 0`) and deaths only among infecteds at rate `d` (`μ = (0, 0, d)`), switching and
recovery rates `p.shifted.α` and `p.shifted.γ`, transmissions `(β 0 - β 1, 0)` of `p`, equal
susceptible net growth, excess mortality `d`, the same shifted coefficients and the same fractional
dynamics as `p` (`EquivalentFractionalDynamics p r`), and `N' = -d * Y 2` on nonnegative states with
positive population. The recovery coefficients may vanish. -/
def SIRSRepresentative (p r : Params) (d : ℝ) : Prop :=
  r.Admissible ∧ r.δ = 0 ∧ r.μ = ![0, 0, d] ∧
  r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧ r.β = ![p.β 0 - p.β 1, 0] ∧
  r.netGrowth 0 = r.netGrowth 1 ∧ r.excessMortality = d ∧
  r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧
  ∀ Y, PopulationState Y → population (r.field Y) = -d * Y 2

private theorem population_scale {n : ℕ} (c : ℝ) (Y : State n) :
    population (fun i => c * Y i) = c * population Y := by
  simp [population, Finset.mul_sum]

private theorem state_scale {n : ℕ} (c : ℝ) (hc : 0 < c) (Y : State n)
    (hY : PopulationState Y) : PopulationState (fun i => c * Y i) := by
  exact ⟨fun i => mul_nonneg hc.le (hY.1 i), by
    rw [population_scale]
    exact mul_pos hc hY.2⟩

private theorem correction_eq {n : ℕ} (ν Y : State n) (i : Fin n) :
    correction ν Y i = Y i * ((∑ k, ν k * Y k) - ν i * population Y) := by
  classical
  have hterm (j k : Fin n) : correctionTensor ν i j k * Y j * Y k =
      ((if i = j then (ν k - ν j) * Y j * Y k else 0) +
        (if i = k then (ν j - ν k) * Y j * Y k else 0)) / 2 := by
    simp only [correctionTensor, add_div, add_mul]
    split_ifs <;> ring
  have hsum : (∑ k, (ν k - ν i) * Y i * Y k) =
      Y i * ((∑ k, ν k * Y k) - ν i * population Y) := by
    calc
      _ = ∑ k, (Y i * (ν k * Y k) - (Y i * ν i) * Y k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp [population]
        ring
  have hsum' : (∑ k, (ν k - ν i) * Y k * Y i) =
      Y i * ((∑ k, ν k * Y k) - ν i * population Y) := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [correction, hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => if i = j then
    (ν k - ν j) * Y j * Y k else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum, hsum']
  ring

private theorem projected_eq {n : ℕ} (ν : State n) (V : State n → State n)
    (Y : State n) (hN : population Y ≠ 0) (i : Fin n) :
    projectedField ν V Y i = V Y i - (∑ j, ν j * Y j) / population Y * Y i := by
  rw [projectedField, correction_eq]
  field_simp
  ring

private theorem population_deriv {n : ℕ} (V : State n → State n)
    (Y : ℝ → State n) (t : ℝ)
    (hD : ∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) :
    HasDerivAt (fun s => population (Y s)) (population (V (Y t))) t := by
  exact HasDerivAt.fun_sum (fun i _ => hD i)

private theorem fractions_deriv {n : ℕ} (V : State n → State n)
    (Y : ℝ → State n) (t : ℝ) (hN : population (Y t) ≠ 0)
    (hD : ∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) (i : Fin n) :
    HasDerivAt (fun s => fractions (Y s) i) (normalizedVelocity V (Y t) i) t := by
  have h := (hD i).fun_div (population_deriv V Y t hD) hN
  convert h using 1
  · rfl
  · dsimp [normalizedVelocity]
    field_simp

private theorem fractions_population {n : ℕ} (Y : State n) (hN : population Y ≠ 0) :
    population (fractions Y) = 1 := by
  dsimp [population, fractions]
  rw [← Finset.sum_div]
  exact div_self hN

private theorem projection_state {n : ℕ} (ν : State n) (V : State n → State n)
    (hB : ∀ Y, PopulationState Y → population (V Y) = ∑ i, ν i * Y i)
    (Y : State n) (hY : PopulationState Y) :
    (∀ i, (∑ j, ν j * Y j) / population Y * Y i =
      ν i * Y i + correction ν Y i / population Y) ∧
    population (projectedField ν V Y) = 0 ∧
    normalizedVelocity V Y = fun i => projectedField ν V Y i / population Y := by
  have hN := ne_of_gt hY.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [correction_eq]
    field_simp
    ring
  · change (∑ i, projectedField ν V Y i) = 0
    simp_rw [projected_eq ν V Y hN]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change population (V Y) - (∑ j, ν j * Y j) / population Y * population Y = 0
    rw [hB Y hY, div_mul_cancel₀ _ hN, sub_self]
  · funext i
    dsimp [normalizedVelocity]
    rw [hB Y hY, projected_eq ν V Y hN]
    ring

private theorem projection_homogeneous {n : ℕ} (ν : State n)
    (V : State n → State n)
    (hV : ∀ c : ℝ, 0 < c → ∀ Y, PopulationState Y →
      V (fun i => c * Y i) = fun i => c * V Y i)
    (c : ℝ) (hc : 0 < c) (Y : State n) (hY : PopulationState Y) :
    projectedField ν V (fun i => c * Y i) = fun i => c * projectedField ν V Y i := by
  have hN := ne_of_gt hY.2
  have hNc := ne_of_gt (state_scale c hc Y hY).2
  funext i
  rw [projected_eq ν V _ hNc, projected_eq ν V Y hN, hV c hc Y hY,
    population_scale]
  dsimp
  simp_rw [mul_left_comm (ν _) c]
  rw [← Finset.mul_sum]
  field_simp

private theorem projection_law : ProjectionLaw := by
  intro n ν V hB
  have hState := projection_state ν V hB
  have hDeriv (Y : ℝ → State n) (t : ℝ) (hY : PopulationState (Y t))
      (hD : ∀ i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) (i : Fin n) :
      HasDerivAt (fun s => fractions (Y s) i)
        (projectedField ν V (Y t) i / population (Y t)) t := by
    simpa only [(hState (Y t) hY).2.2] using
      fractions_deriv V Y t (ne_of_gt hY.2) hD i
  refine ⟨hState, hDeriv, ?_⟩
  intro hV
  have hHom := projection_homogeneous ν V hV
  have hAut (Y : State n) (hY : PopulationState Y) :
      normalizedVelocity V Y = projectedField ν V (fractions Y) := by
    rw [(hState Y hY).2.2]
    have h := hHom (1 / population Y) (one_div_pos.mpr hY.2) Y hY
    funext i
    have hi := congr_fun h i
    change _ = projectedField ν V (fun j => Y j / population Y) i
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hi.symm
  refine ⟨hHom, hAut, ?_⟩
  intro Y t hY hD i
  simpa only [hAut (Y t) hY] using
    fractions_deriv V Y t (ne_of_gt hY.2) hD i

private theorem mass_action_balance (β : ℝ) (Y : State 2) :
    population (massAction β Y) = 0 := by
  simp [population, massAction, Fin.sum_univ_two]

private theorem conserved_population {n : ℕ} (V : State n → State n)
    (hV : ∀ Y, population (V Y) = 0) (Y : ℝ → State n)
    (hD : ∀ t i, HasDerivAt (fun s => Y s i) (V (Y t) i) t) (t : ℝ) :
    population (Y t) = population (Y 0) := by
  have h (s : ℝ) : HasDerivAt (fun s => population (Y s)) 0 s := by
    simpa only [hV] using population_deriv V Y s (hD s)
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

private theorem mass_action_law : MassActionLaw := by
  refine ⟨?_, ?_⟩
  · intro β Y hD t
    exact conserved_population (massAction β) (mass_action_balance β) Y hD t
  · intro β Y t hβ hY hUnit hProd hD
    have hN := ne_of_gt hY.2
    have hZero : projectedField 0 (massAction β) (Y t) = massAction β (Y t) := by
      funext i
      simp [projectedField, correction, correctionTensor]
    have hVelocity : normalizedVelocity (massAction β) (Y t) 0 =
        -β * population (Y t) * fractions (Y t) 0 * fractions (Y t) 1 := by
      unfold normalizedVelocity
      rw [mass_action_balance]
      simp only [mul_zero, zero_div, sub_zero, massAction, Matrix.cons_val_zero, fractions]
      field_simp
    refine ⟨hZero, ?_, ?_⟩
    · simpa only [hVelocity] using fractions_deriv (massAction β) Y t hN hD 0
    · simp only [massAction, Matrix.cons_val_zero, fractions]
      intro h
      have hEq : (Y t 0 * Y t 1) * (population (Y t) - 1) = 0 := by
        field_simp at h
        nlinarith [h]
      have hNonzero := mul_ne_zero hProd (sub_ne_zero.mpr hUnit)
      exact hNonzero hEq

private theorem master_balance (p : Params) (hP : p.Admissible) (Y : State 3) :
    population (p.field Y) = ∑ i, p.netGrowth i * Y i := by
  have hq : p.q 1 = 1 - p.q 0 := by linarith [hP.2.2.1]
  simp only [population, Fin.sum_univ_three, Params.field, Params.netGrowth,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hq]
  ring

private theorem master_normalization (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1) (Y : State 3) (hY : PopulationState Y) :
    normalizedVelocity p.field Y = p.shifted.field (fractions Y) := by
  have hN := ne_of_gt hY.2
  have hq : p.q 1 = 1 - p.q 0 := by linarith [hP.2.2.1]
  have hμ : p.μ 1 = p.δ 1 - p.δ 0 + p.μ 0 := by
    dsimp [Params.netGrowth] at hGrowth
    linarith
  have hN' : Y 0 + Y 1 + Y 2 ≠ 0 := by
    simpa only [population, Fin.sum_univ_three] using hN
  funext i
  unfold normalizedVelocity
  rw [master_balance p hP]
  fin_cases i <;>
    simp [Params.field, ReducedParams.field, Params.shifted, Params.netGrowth,
      fractions, population, Fin.sum_univ_three, hq, hμ] <;>
    field_simp <;> ring

private theorem fractions_simplex (Y : State 3) (hY : PopulationState Y) :
    Simplex (fractions Y) := by
  exact ⟨fun i => div_nonneg (hY.1 i) hY.2.le,
    fractions_population Y (ne_of_gt hY.2)⟩

private theorem equivalent_models (p r : Params) (hP : p.Admissible)
    (hR : r.Admissible) (hPν : p.netGrowth 0 = p.netGrowth 1)
    (hRν : r.netGrowth 0 = r.netGrowth 1) (hShift : r.shifted = p.shifted) :
    EquivalentFractionalDynamics p r := by
  have hField (x : State 3) (hx : Simplex x) :
      normalizedVelocity p.field x = normalizedVelocity r.field x := by
    have hState : PopulationState x := ⟨hx.1, by rw [hx.2]; exact zero_lt_one⟩
    rw [master_normalization p hP hPν x hState,
      master_normalization r hR hRν x hState, hShift]
  refine ⟨hField, ?_⟩
  intro J x
  constructor
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    intro i
    simpa only [← hField (x t) (h t ht).1] using (h t ht).2 i
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    intro i
    simpa only [hField (x t) (h t ht).1] using (h t ht).2 i

private theorem shifted_nonnegative (p : Params) (hP : p.Admissible) :
    (∀ i, 0 ≤ p.shifted.α i) ∧ ∀ i, 0 ≤ p.shifted.γ i := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact add_nonneg (hP.1 0).1 (mul_nonneg (hP.1 1).2.2.2 (hP.2.1 0).1)
    · exact add_nonneg (hP.1 1).1 (mul_nonneg (hP.1 0).2.2.2 (hP.2.1 1).1)
  · intro i
    exact add_nonneg (hP.1 i).2.2.1
      (mul_nonneg (mul_nonneg (hP.1 i).2.2.2 (sub_nonneg.mpr hP.2.2.2.2))
        (hP.2.1 2).1)

private noncomputable def representative (p : Params) (d : ℝ) (β : Fin 2 → ℝ) :
    Params :=
  { α := p.shifted.α, β := β, γ := p.shifted.γ, δ := 0, μ := ![0, 0, d],
    q := p.q, pI := p.pI }

private theorem representative_admissible (p : Params) (hP : p.Admissible)
    (d : ℝ) (hd : 0 ≤ d) (β : Fin 2 → ℝ) (hβ : ∀ i, 0 ≤ β i) :
    (representative p d β).Admissible := by
  have h := shifted_nonnegative p hP
  refine ⟨fun i => ⟨h.1 i, hβ i, h.2 i, (hP.1 i).2.2.2⟩, ?_,
    hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
  intro i
  fin_cases i <;> simp [representative, hd]

private theorem representative_growth (p : Params) (d : ℝ) (β : Fin 2 → ℝ) :
    (representative p d β).netGrowth 0 = (representative p d β).netGrowth 1 := by
  rfl

private theorem representative_excess (p : Params) (d : ℝ) (β : Fin 2 → ℝ) :
    (representative p d β).excessMortality = d := by
  simp [Params.excessMortality, Params.netGrowth, representative]

private theorem representative_shift (p : Params) (d : ℝ) (β : Fin 2 → ℝ)
    (hβ : ∀ i, β i - d = p.shifted.β i) :
    (representative p d β).shifted = p.shifted := by
  unfold Params.shifted
  congr 1
  · simp [Params.shifted, representative]
  · funext i
    simpa [Params.shifted, Params.netGrowth, representative, sub_eq_add_neg] using hβ i
  · simp [Params.shifted, representative]

private theorem representative_balance (p : Params) (hP : p.Admissible)
    (d : ℝ) (hd : 0 ≤ d) (β : Fin 2 → ℝ) (hβ : ∀ i, 0 ≤ β i) (Y : State 3) :
    population ((representative p d β).field Y) = -d * Y 2 := by
  rw [master_balance _ (representative_admissible p hP d hd β hβ)]
  simp [Fin.sum_univ_three, Params.netGrowth, representative]

private theorem transmission_order (p : Params)
    (h : p.shifted.β 1 < p.shifted.β 0) : p.β 1 < p.β 0 := by
  dsimp [Params.shifted] at h
  linarith

private theorem constant_representative (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1)
    (hOrder : p.shifted.β 1 < p.shifted.β 0) (hLess : p.excessMortality < p.β 1) :
    ∃ r : Params, r.Admissible ∧ r.δ = 0 ∧ r.μ = 0 ∧
      r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧
      (∀ i, r.β i = p.β i - p.excessMortality ∧ 0 < r.β i) ∧
      r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧ ConstantPopulation r := by
  let β : Fin 2 → ℝ := fun i => p.β i - p.excessMortality
  have hPos : ∀ i, 0 < β i := by
    intro i
    have hOrder' := transmission_order p hOrder
    fin_cases i <;> dsimp [β] <;> linarith
  let r := representative p 0 β
  have hR := representative_admissible p hP 0 (le_refl 0) β (fun i => (hPos i).le)
  have hShift : r.shifted = p.shifted := by
    apply representative_shift
    intro i
    dsimp [β, Params.shifted, Params.excessMortality]
    ring
  refine ⟨r, hR, rfl, ?_, rfl, rfl, fun i => ⟨rfl, hPos i⟩, hShift,
    equivalent_models p r hP hR hGrowth (representative_growth p 0 β) hShift, ?_⟩
  · funext i
    fin_cases i <;> rfl
  · intro Y hD t
    apply conserved_population r.field _ Y hD t
    intro Z
    simpa only [neg_zero, zero_mul] using
      representative_balance p hP 0 (le_refl 0) β (fun i => (hPos i).le) Z

private theorem sirs_representative (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1)
    (hOrder : p.shifted.β 1 < p.shifted.β 0)
    (d : ℝ) (hd : 0 ≤ d) (hShiftD : d = p.excessMortality - p.β 1) :
    SIRSRepresentative p (representative p d ![p.β 0 - p.β 1, 0]) d := by
  let β : Fin 2 → ℝ := ![p.β 0 - p.β 1, 0]
  have hβ : ∀ i, 0 ≤ β i := by
    intro i
    have hOrder' := transmission_order p hOrder
    fin_cases i
    · exact sub_nonneg.mpr hOrder'.le
    · exact le_refl 0
  let r := representative p d β
  have hR := representative_admissible p hP d hd β hβ
  have hShift : r.shifted = p.shifted := by
    apply representative_shift
    intro i
    rw [hShiftD]
    fin_cases i <;> simp [β, Params.shifted, Params.excessMortality] <;> ring
  exact ⟨hR, rfl, rfl, rfl, rfl, rfl, representative_growth p d β,
    representative_excess p d β, hShift,
    equivalent_models p r hP hR hGrowth (representative_growth p d β) hShift,
    fun Y _ => representative_balance p hP d hd β hβ Y⟩

private theorem representative_cases (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1)
    (hOrder : p.shifted.β 1 < p.shifted.β 0) :
    (p.excessMortality < p.β 1 → ∃ r : Params,
      r.Admissible ∧ r.δ = 0 ∧ r.μ = 0 ∧
      r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧
      (∀ i, r.β i = p.β i - p.excessMortality ∧ 0 < r.β i) ∧
      r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧ ConstantPopulation r) ∧
    (p.β 1 < p.excessMortality → ∃ r : Params,
      SIRSRepresentative p r (p.excessMortality - p.β 1) ∧
      0 < r.excessMortality ∧
      ∀ Y, PopulationState Y → 0 < Y 2 → population (r.field Y) < 0) ∧
    (p.excessMortality = p.β 1 → ∃ r : Params,
      SIRSRepresentative p r 0 ∧ ConstantPopulation r) := by
  refine ⟨constant_representative p hP hGrowth hOrder, ?_, ?_⟩
  · intro hLess
    let d := p.excessMortality - p.β 1
    have hd : 0 < d := sub_pos.mpr hLess
    let β : Fin 2 → ℝ := ![p.β 0 - p.β 1, 0]
    let r := representative p d β
    have hS := sirs_representative p hP hGrowth hOrder d hd.le rfl
    refine ⟨r, hS, ?_, ?_⟩
    · rw [representative_excess]
      exact hd
    · intro Y hY hI
      rw [hS.2.2.2.2.2.2.2.2.2.2 Y hY]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hI
  · intro hEqual
    let β : Fin 2 → ℝ := ![p.β 0 - p.β 1, 0]
    let r := representative p 0 β
    have hD : (0 : ℝ) = p.excessMortality - p.β 1 := by rw [hEqual, sub_self]
    have hS := sirs_representative p hP hGrowth hOrder 0 (le_refl 0) hD
    refine ⟨r, hS, ?_⟩
    intro Y hDeriv t
    apply conserved_population r.field _ Y hDeriv t
    intro Z
    rw [master_balance r hS.1]
    simp [r, β, representative, Params.netGrowth, Fin.sum_univ_three]

/-- **Redundancy of birth and death rates in homogeneous SIR-type models.**
The projection law records the demographic correction and fraction derivatives; the autonomous
form requires degree-one homogeneity. The mass-action example includes the necessary condition
`β ≠ 0`, in addition to nonunit population and nonzero compartment product; this example is not in
the source.

For the admissible master model with equal susceptible net growth, normalization gives exactly
the field with `p.shifted` coefficients. Models sharing these coefficients have identical
fractional fields and solution sets. This includes SIRS, SIS, and vaccination specializations
of the master model, and is the criterion for the literature identifications in Section 4.
For strictly ordered shifted transmission, the three excess-mortality cases give respectively
a constant-population representative with positive transmissions, an SI(R)S representative
with positive infected excess mortality, and a constant-population SI(R)S representative.
Variable population in the middle case means `N' = -d I`; it is strictly decreasing where
infecteds are present. Nonnegativity and positive population are explicit normalization domains.

Source: Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic
SIR Models", Fractal and Fractional 7 (2023), 313, Sections 2–4,
https://doi.org/10.3390/fractalfract7040313; arXiv:2302.04223, Sections 2–4,
https://doi.org/10.48550/arXiv.2302.04223. -/
public theorem demographic_redundancy (p : Params) (hP : p.Admissible)
    (hGrowth : p.netGrowth 0 = p.netGrowth 1) :
    ProjectionLaw ∧ MassActionLaw ∧
    (∀ Y, PopulationState Y →
      population (p.field Y) = ∑ i, p.netGrowth i * Y i) ∧
    (∀ Y, PopulationState Y →
      normalizedVelocity p.field Y = p.shifted.field (fractions Y)) ∧
    (∀ (Y : ℝ → State 3) (t : ℝ), PopulationState (Y t) →
      (∀ i, HasDerivAt (fun s => Y s i) (p.field (Y t) i) t) →
      Simplex (fractions (Y t)) ∧
      ∀ i, HasDerivAt (fun s => fractions (Y s) i) (p.shifted.field (fractions (Y t)) i) t) ∧
    (∀ (r : Params), r.Admissible → r.netGrowth 0 = r.netGrowth 1 →
      r.shifted = p.shifted → EquivalentFractionalDynamics p r) ∧
    (p.shifted.β 1 < p.shifted.β 0 →
      (p.excessMortality < p.β 1 → ∃ r : Params,
        r.Admissible ∧ r.δ = 0 ∧ r.μ = 0 ∧
        r.α = p.shifted.α ∧ r.γ = p.shifted.γ ∧
        (∀ i, r.β i = p.β i - p.excessMortality ∧ 0 < r.β i) ∧
        r.shifted = p.shifted ∧ EquivalentFractionalDynamics p r ∧ ConstantPopulation r) ∧
      (p.β 1 < p.excessMortality → ∃ r : Params,
        SIRSRepresentative p r (p.excessMortality - p.β 1) ∧
        0 < r.excessMortality ∧
        ∀ Y, PopulationState Y → 0 < Y 2 → population (r.field Y) < 0) ∧
      (p.excessMortality = p.β 1 → ∃ r : Params,
        SIRSRepresentative p r 0 ∧ ConstantPopulation r))
    := by
  refine ⟨projection_law, mass_action_law, fun Y _ => master_balance p hP Y,
    master_normalization p hP hGrowth, ?_, ?_, representative_cases p hP hGrowth⟩
  · intro Y t hY hD
    refine ⟨fractions_simplex (Y t) hY, ?_⟩
    intro i
    simpa only [master_normalization p hP hGrowth (Y t) hY] using
      fractions_deriv p.field Y t (ne_of_gt hY.2) hD i
  · intro r hR hRν hShift
    exact equivalent_models p r hP hR hGrowth hRν hShift


end WantedExt.Biology.DemographicRedundancyWanted
