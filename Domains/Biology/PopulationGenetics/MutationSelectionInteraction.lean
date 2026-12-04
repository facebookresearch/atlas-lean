/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Dynamics.EquilibriumStability
public import Domains.Biology.PopulationGenetics.Selection

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Equilibria of the mutation–selection equation with pairwise interaction

An infinite population carries two types, type `0` (fit) and type `1` (unfit); `y` is the
frequency of type `1`. Type `0` reproduces at the extra selective rate `s ≥ 0` and at the extra
interactive rate `γ (1 - y)`, `γ ≥ 0` (a type-`0` individual reproduces when a random partner is
also of type `0`). Both types mutate at rate `u > 0`, to type `0` with probability `ν₀` and to type
`1` with probability `ν₁ = 1 - ν₀`. The frequency of type `1` solves the **mutation–selection
equation with pairwise interaction** (Baake, Cordero and Hummel 2022, eq. (2.1))

  `y' = F(y) = -y (1 - y) [s + γ (1 - y)] + u ν₁ (1 - y) - u ν₀ y`,

with `F = field s γ u ν₀`; `IsSolution s γ u ν₀ y` says that `y` solves it on `[0, ∞)`. Its
right-hand side is `y (m₁ - w̄) + u ν₁ (1 - y) - u ν₀ y`, where `m₁` is the marginal fitness of
allele `1` and `w̄` the mean fitness under Hardy–Weinberg proportions with the genotype fitnesses
`w₀₀ = 1 + 2s + γ`, `w₀₁ = w₁₀ = 1 + s`, `w₁₁ = 1` (`genotypeFitness`): the diploid
mutation–selection equation for the frequency `y` of allele `1` (`field_eq_diploid`; the source's
Remark 2.1).

For unidirectional mutation `ν₀ = 0` the right-hand side factors as
`F(y) = (1 - y) (γ y² - (γ + s) y + u)` (`field_zero_eq`). For `γ > 0` the discriminant
`(γ + s)² - 4 u γ` of the quadratic factor vanishes exactly at the critical mutation rate
`u⋆ = (1 / γ) ((s + γ) / 2)²` (`criticalRate`, `discriminant_eq_zero_iff`), and for `u ≤ u⋆` the
factor is `γ (y - ȳ₋) (y - ȳ₊)` with `ȳ∓ = (γ + s ∓ √((γ + s)² - 4 u γ)) / (2 γ)` (`yMinus`,
`yPlus`, `quadratic_eq_mul`). The source sorts the parameters with `γ > 0` into the regions `Θ₁`,
`Θ₂ᵃ`, `Θ₂ᵇ` and `Θ₃` (`ThetaOne`, `ThetaTwoA`, `ThetaTwoB`, `ThetaThree`).

## Main results

* `equilibria_and_convergence`: the source's Proposition 2.3 as far as the page states it (the
  equilibria for `ν₀ = 0`, and their stability for `γ = 0` and for `u > u⋆`; not its Table 1),
  Corollary 2.4 (the limit of every solution started in `[0, 1]`, region by region, for `γ > 0`,
  with the positions of `ȳ∓` that make the fit type persist in `Θ₂ᵃ` and the dynamics bistable
  in `Θ₂ᵇ ∪ Θ₃`) and Proposition 3.1 (`ȳ₋ → u / s` as `γ → 0⁺`), together with the well-posedness of
  the equation on `[0, 1]`, its diploid form and the factorization above.

## Conventions

Time is measured in units of the neutral reproduction rate `1`, and `s`, `γ` and `u` are rates
per individual per unit time: the source obtains the equation as the large-population limit of a
Moran model of `N` haploid individuals without rescaling time or parameters (its
Proposition 2.7). They are not the diffusion-scaled `σ = 2Ns` and `θ = 4Nu` of
`Domains/Biology/README.md`.

An equilibrium is a zero of `F`. Stability uses the notions of
`MathlibExt.Dynamics.EquilibriumStability` for the solutions on `[0, ∞)`: "stable" means that a
solution on `[0, ∞)` exists from every starting value and that the equilibrium is Lyapunov stable
and attracts every solution that starts close enough (the source defines a stable equilibrium as
one attracting all nearby solutions, and also calls it locally asymptotically stable); "stable in
`[0, 1]`" means the same for the solutions starting in `[0, 1]`, and "unstable" not stable.

## References

* E. Baake, F. Cordero and S. Hummel, *Lines of descent in the deterministic mutation–selection
  model with pairwise interaction*, Ann. Appl. Probab. 32 (2022), 2400–2447,
  doi:10.1214/21-AAP1736. Numbering as in arXiv:1812.00872v3: Section 2.1 with eq. (2.1) and
  Remark 2.1, Proposition 2.3, eq. (2.3), Corollary 2.4, and Proposition 3.1.
-/

@[expose] public section

open Set Filter Topology
open MathlibExt.Dynamics.EquilibriumStability MathlibExt.Analysis.ODE
open MathlibExt.Biology.PopulationGenetics.Selection

namespace Domains.Biology.PopulationGenetics.MutationSelectionInteraction

/-- The right-hand side `F(y) = -y (1 - y) [s + γ (1 - y)] + u ν₁ (1 - y) - u ν₀ y`, with
`ν₁ = 1 - ν₀`, of the mutation–selection equation with pairwise interaction (Baake, Cordero and
Hummel, eq. (2.1)), at the type-`1` frequency `y`, for the selective rate `s`, the interaction rate
`γ`, the mutation rate `u` and the probability `ν₀` that a mutation produces type `0`. -/
def field (s γ u ν₀ y : ℝ) : ℝ :=
  -y * (1 - y) * (s + γ * (1 - y)) + u * (1 - ν₀) * (1 - y) - u * ν₀ * y

/-- `y` solves the mutation–selection equation with pairwise interaction `y' = field s γ u ν₀ y`
on `[0, ∞)`: at every `t ≥ 0` it has the derivative `field s γ u ν₀ (y t)` within `[0, ∞)`
(one-sided at `t = 0`). -/
def IsSolution (s γ u ν₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  IsIntegralCurveOn y (fun _ => field s γ u ν₀) (Ici 0)

/-- The genotype fitnesses `w₀₀ = 1 + 2s + γ`, `w₀₁ = w₁₀ = 1 + s` and `w₁₁ = 1` of the source's
Remark 2.1, indexed by the alleles `0` (fit) and `1` (unfit). -/
def genotypeFitness (s γ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![1 + 2 * s + γ, 1 + s], ![1 + s, 1]]

/-- The critical mutation rate `u⋆ = (1 / γ) ((s + γ) / 2)²` of the source's Proposition 2.3,
for the interaction rate `γ > 0`. -/
noncomputable def criticalRate (s γ : ℝ) : ℝ := 1 / γ * ((s + γ) / 2) ^ 2

/-- The equilibrium `ȳ₋ = (γ + s - √((γ + s)² - 4 u γ)) / (2 γ)` of the source's Proposition 2.3:
for `γ > 0` and `u ≤ u⋆`, the smaller root of the quadratic factor `γ y² - (γ + s) y + u` of the
right-hand side for `ν₀ = 0` (`quadratic_eq_mul`, `yMinus_le_yPlus`). -/
noncomputable def yMinus (s γ u : ℝ) : ℝ := (γ + s - √((γ + s) ^ 2 - 4 * u * γ)) / (2 * γ)

/-- The equilibrium `ȳ₊ = (γ + s + √((γ + s)² - 4 u γ)) / (2 γ)` of the source's
Proposition 2.3: for `γ > 0` and `u ≤ u⋆`, the larger root of the quadratic factor
`γ y² - (γ + s) y + u` of the right-hand side for `ν₀ = 0` (`quadratic_eq_mul`,
`yMinus_le_yPlus`). -/
noncomputable def yPlus (s γ u : ℝ) : ℝ := (γ + s + √((γ + s) ^ 2 - 4 * u * γ)) / (2 * γ)

-- At `γ = 0`, Lean's `1 / 0 = 0` gives `criticalRate s 0 = 0`, while the source reads `u⋆` as
-- `∞`; the regions below are used only for `γ > 0`, where they are the source's.

/-- The source's parameter region `Θ₁` (eq. (2.3)) for `γ > 0`: `u > u⋆`, or `γ ≤ s ≤ u ≤ u⋆`,
with `u⋆ = criticalRate s γ`. -/
def ThetaOne (s γ u : ℝ) : Prop :=
  criticalRate s γ < u ∨ (γ ≤ s ∧ s ≤ u ∧ u ≤ criticalRate s γ)

/-- The source's parameter region `Θ₂ᵃ` (eq. (2.3)): `u < s`, or `u = s < γ`. -/
def ThetaTwoA (s γ u : ℝ) : Prop := u < s ∨ (u = s ∧ s < γ)

/-- The source's parameter region `Θ₂ᵇ` (eq. (2.3)) for `γ > 0`: `s < γ` and `u = u⋆`, with
`u⋆ = criticalRate s γ`. -/
def ThetaTwoB (s γ u : ℝ) : Prop := s < γ ∧ u = criticalRate s γ

/-- The source's parameter region `Θ₃` (eq. (2.3)) for `γ > 0`: `s < u < u⋆` and `s < γ`, with
`u⋆ = criticalRate s γ`. -/
def ThetaThree (s γ u : ℝ) : Prop := s < u ∧ u < criticalRate s γ ∧ s < γ

variable {s γ u ν₀ : ℝ}

/-! ### The right-hand side -/

-- The diploid form of the right-hand side (the source's Remark 2.1).
theorem field_eq_diploid (s γ u ν₀ y : ℝ) :
    field s γ u ν₀ y = y * (marginalFitness ![1 - y, y] (genotypeFitness s γ) 1 -
      diploidMeanFitness ![1 - y, y] (genotypeFitness s γ)) + u * (1 - ν₀) * (1 - y) -
        u * ν₀ * y := by
  simp only [field, marginalFitness, diploidMeanFitness, genotypeFitness, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

-- For `ν₀ = 0` the right-hand side factors as `(1 - y) (γ y² - (γ + s) y + u)`.
theorem field_zero_eq (s γ u y : ℝ) :
    field s γ u 0 y = (1 - y) * (γ * y ^ 2 - (γ + s) * y + u) := by
  simp only [field]
  ring

-- The equilibria for `ν₀ = 0` are `1` and the zeros of the quadratic factor.
theorem field_zero_eq_zero_iff (y : ℝ) :
    field s γ u 0 y = 0 ↔ y = 1 ∨ γ * y ^ 2 - (γ + s) * y + u = 0 := by
  rw [field_zero_eq, mul_eq_zero, sub_eq_zero, eq_comm]

theorem field_zero_one (s γ u : ℝ) : field s γ u 0 1 = 0 := by
  simp [field_zero_eq]

theorem locallyLipschitz_field (s γ u ν₀ : ℝ) : LocallyLipschitz (field s γ u ν₀) := by
  have h : ContDiff ℝ 1 (field s γ u ν₀) := by
    unfold field
    fun_prop
  exact h.locallyLipschitz

/-! ### Well-posedness on `[0, 1]` -/

-- From every `y₀ ∈ [0, 1]` a solution exists, and it stays in `[0, 1]` (`u ≥ 0`, `ν₀ ∈ [0, 1]`).
theorem exists_isSolution (hu : 0 ≤ u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc (0 : ℝ) 1) :
    ∃ y, IsSolution s γ u ν₀ y ∧ y 0 = y₀ ∧ ∀ t ∈ Ici (0 : ℝ), y t ∈ Icc 0 1 := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    ((locallyLipschitz_field s γ u ν₀).locallyLipschitzOn (s := Icc 0 1))
  obtain ⟨y, hy0, hybox, hy⟩ := exists_forall_hasDerivAt_mem_Icc zero_le_one hK
    (by simp only [field]; nlinarith [hν₀.2]) (by simp only [field]; nlinarith [hν₀.1]) 0 hy₀
  exact ⟨y, fun t ht => (hy t ht).hasDerivWithinAt, hy0, hybox⟩

-- Two solutions with the same initial value agree on `[0, ∞)`.
theorem IsSolution.eqOn {y z : ℝ → ℝ} (hy : IsSolution s γ u ν₀ y)
    (hz : IsSolution s γ u ν₀ z) (h : y 0 = z 0) : EqOn y z (Ici 0) :=
  eqOn_Ici_of_isIntegralCurveOn (locallyLipschitz_field s γ u ν₀) hy hz h

-- `[0, 1]` is forward invariant (`u ≥ 0`, `ν₀ ∈ [0, 1]`).
theorem IsSolution.mem_Icc (hu : 0 ≤ u) (hν₀ : ν₀ ∈ Icc (0 : ℝ) 1) {y : ℝ → ℝ}
    (hy : IsSolution s γ u ν₀ y) (hy0 : y 0 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    y t ∈ Icc 0 1 := by
  obtain ⟨z, hz, hz0, hzbox⟩ := exists_isSolution (s := s) (γ := γ) hu hν₀ hy0
  rw [hy.eqOn hz hz0.symm ht]
  exact hzbox t ht

/-! ### The critical rate and the roots of the quadratic factor -/

theorem criticalRate_eq (s γ : ℝ) : criticalRate s γ = (γ + s) ^ 2 / (4 * γ) := by
  unfold criticalRate
  ring

theorem discriminant_nonneg_iff (hγ : 0 < γ) :
    0 ≤ (γ + s) ^ 2 - 4 * u * γ ↔ u ≤ criticalRate s γ := by
  rw [criticalRate_eq, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem discriminant_pos_iff (hγ : 0 < γ) :
    0 < (γ + s) ^ 2 - 4 * u * γ ↔ u < criticalRate s γ := by
  rw [criticalRate_eq, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

-- The discriminant vanishes exactly at `u = u⋆`.
theorem discriminant_eq_zero_iff (hγ : 0 < γ) :
    (γ + s) ^ 2 - 4 * u * γ = 0 ↔ u = criticalRate s γ := by
  rw [criticalRate_eq, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem le_criticalRate (hγ : 0 < γ) : s ≤ criticalRate s γ := by
  rw [criticalRate_eq, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (γ - s)]

theorem lt_criticalRate (hγ : 0 < γ) (hsγ : s ≠ γ) : s < criticalRate s γ := by
  rw [criticalRate_eq, lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hsγ.symm)]

-- For `γ > 0` and `u ≤ u⋆`, the quadratic factor is `γ (y - ȳ₋) (y - ȳ₊)`.
theorem quadratic_eq_mul (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) (y : ℝ) :
    γ * y ^ 2 - (γ + s) * y + u = γ * (y - yMinus s γ u) * (y - yPlus s γ u) := by
  have hsq := Real.sq_sqrt ((discriminant_nonneg_iff hγ).2 hu)
  unfold yMinus yPlus
  set r := √((γ + s) ^ 2 - 4 * u * γ)
  field_simp
  linear_combination hsq

theorem field_zero_eq_mul (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) (y : ℝ) :
    field s γ u 0 y = γ * (1 - y) * (y - yMinus s γ u) * (y - yPlus s γ u) := by
  rw [field_zero_eq, quadratic_eq_mul hγ hu]
  ring

theorem yMinus_le_yPlus (hγ : 0 < γ) : yMinus s γ u ≤ yPlus s γ u := by
  unfold yMinus yPlus
  gcongr
  linarith [Real.sqrt_nonneg ((γ + s) ^ 2 - 4 * u * γ)]

theorem yMinus_lt_yPlus (hγ : 0 < γ) (hu : u < criticalRate s γ) :
    yMinus s γ u < yPlus s γ u := by
  unfold yMinus yPlus
  gcongr
  linarith [Real.sqrt_pos.2 ((discriminant_pos_iff hγ).2 hu)]

theorem yPlus_lt_one (hγ : 0 < γ) (hsγ : s < γ) (hsu : s < u) : yPlus s γ u < 1 := by
  unfold yPlus
  rw [div_lt_one (by positivity)]
  have : √((γ + s) ^ 2 - 4 * u * γ) < γ - s := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

theorem yMinus_pos (hγ : 0 < γ) (hs : 0 ≤ s) (hu : 0 < u) : 0 < yMinus s γ u := by
  unfold yMinus
  have : √((γ + s) ^ 2 - 4 * u * γ) < γ + s := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact div_pos (by linarith) (by positivity)

-- For `u < s`: `ȳ₋ < 1 < ȳ₊`.
theorem yMinus_lt_one_lt_yPlus (hγ : 0 < γ) (hus : u < s) :
    yMinus s γ u < 1 ∧ 1 < yPlus s γ u := by
  have hu : u ≤ criticalRate s γ := hus.le.trans (le_criticalRate hγ)
  have h1 := quadratic_eq_mul hγ hu 1
  have hle := yMinus_le_yPlus (s := s) (u := u) hγ
  have hneg : (1 - yMinus s γ u) * (1 - yPlus s γ u) < 0 := by
    by_contra! h
    nlinarith
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

-- For `u = s < γ`: `ȳ₋ = s / γ < 1` and `ȳ₊ = 1`.
theorem yMinus_lt_one_of_eq (hsγ : s < γ) (hus : u = s) (hs : 0 ≤ s) :
    yMinus s γ u < 1 ∧ yPlus s γ u = 1 := by
  have hγ : 0 < γ := hs.trans_lt hsγ
  have hD : (γ + s) ^ 2 - 4 * u * γ = (γ - s) ^ 2 := by rw [hus]; ring
  have hsq : √((γ + s) ^ 2 - 4 * u * γ) = γ - s := by
    rw [hD, Real.sqrt_sq (by linarith)]
  unfold yMinus yPlus
  rw [hsq]
  constructor
  · rw [div_lt_one (by positivity)]
    linarith
  · field_simp
    ring

/-! ### Equilibria for `ν₀ = 0` -/

theorem field_eq_zero_iff_of_zero_zero (hu : u ≠ 0) (y : ℝ) : field 0 0 u 0 y = 0 ↔ y = 1 := by
  rw [field_zero_eq_zero_iff]
  simp [hu]

theorem field_eq_zero_iff_of_gamma_eq_zero (hs : 0 < s) (y : ℝ) :
    field s 0 u 0 y = 0 ↔ y = 1 ∨ y = u / s := by
  rw [field_zero_eq_zero_iff, eq_div_iff hs.ne']
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

-- For `γ > 0` and `u > u⋆` the quadratic factor is positive.
theorem quadratic_pos (hγ : 0 < γ) (hu : criticalRate s γ < u) (y : ℝ) :
    0 < γ * y ^ 2 - (γ + s) * y + u := by
  rw [criticalRate_eq, div_lt_iff₀ (by positivity)] at hu
  nlinarith [sq_nonneg (2 * γ * y - (γ + s))]

theorem field_eq_zero_iff_of_lt (hγ : 0 < γ) (hu : criticalRate s γ < u) (y : ℝ) :
    field s γ u 0 y = 0 ↔ y = 1 := by
  rw [field_zero_eq_zero_iff]
  have := quadratic_pos hγ hu y
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

theorem field_eq_zero_iff_of_le (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) (y : ℝ) :
    field s γ u 0 y = 0 ↔ y = 1 ∨ y = yMinus s γ u ∨ y = yPlus s γ u := by
  rw [field_zero_eq_zero_iff, quadratic_eq_mul hγ hu, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]
  simp [hγ.ne']

/-! ### Stability -/

-- If `F > 0` below `1` and `F < 0` above `1`, then a solution exists from every starting value,
-- and `1` is stable.
private lemma stable_one (hpos : ∀ y < 1, 0 < field s γ u 0 y)
    (hneg : ∀ y, 1 < y → field s γ u 0 y < 0) :
    (∀ y₀, ∃ y, IsSolution s γ u 0 y ∧ y 0 = y₀) ∧
      IsLyapunovStable (IsSolution s γ u 0) 1 univ ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) 1 (Metric.ball 1 δ) := by
  obtain ⟨h1, h2⟩ := isLyapunovStable_of_pos_of_neg (locallyLipschitz_field s γ u 0)
    (a := 1) (b := 0) (c := 2) zero_lt_one one_lt_two (field_zero_one s γ u)
    (fun y hy => hpos y hy.2) (fun y hy => hneg y hy.1) univ
  refine ⟨fun y₀ => ?_, h1, 1, one_pos, fun p hp hp0 => h2 p hp ⟨mem_univ _, ?_⟩⟩
  · obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      ((locallyLipschitz_field s γ u 0).locallyLipschitzOn (s := Icc (min y₀ 1) (max y₀ 1)))
    have hlo : 0 ≤ field s γ u 0 (min y₀ 1) := by
      rcases (min_le_right y₀ 1).lt_or_eq with h | h
      · exact (hpos _ h).le
      · rw [h, field_zero_one]
    have hhi : field s γ u 0 (max y₀ 1) ≤ 0 := by
      rcases (le_max_right y₀ 1).lt_or_eq with h | h
      · exact (hneg _ h).le
      · rw [← h, field_zero_one]
    obtain ⟨y, hy0, -, hy⟩ := exists_forall_hasDerivAt_mem_Icc (min_le_max) hK hlo hhi 0
      ⟨min_le_left y₀ 1, le_max_left y₀ 1⟩
    exact ⟨y, fun t ht => (hy t ht).hasDerivWithinAt, hy0⟩
  · rw [Real.ball_eq_Ioo] at hp0
    exact ⟨by linarith [hp0.1], by linarith [hp0.2]⟩

theorem stable_one_of_zero_zero (hu : 0 < u) :
    (∀ y₀, ∃ y, IsSolution 0 0 u 0 y ∧ y 0 = y₀) ∧ IsLyapunovStable (IsSolution 0 0 u 0) 1 univ ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution 0 0 u 0) 1 (Metric.ball 1 δ) :=
  stable_one (fun y hy => by rw [field_zero_eq]; nlinarith)
    (fun y hy => by rw [field_zero_eq]; nlinarith)

theorem stable_one_of_lt (hγ : 0 < γ) (hu : criticalRate s γ < u) :
    (∀ y₀, ∃ y, IsSolution s γ u 0 y ∧ y 0 = y₀) ∧ IsLyapunovStable (IsSolution s γ u 0) 1 univ ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) 1 (Metric.ball 1 δ) :=
  stable_one (fun y hy => by rw [field_zero_eq]; nlinarith [quadratic_pos hγ hu y])
    (fun y hy => by rw [field_zero_eq]; nlinarith [quadratic_pos hγ hu y])

-- For `γ = 0 < s`, the smaller of the equilibria `1` and `u / s` is stable in `[0, 1]`.
theorem stable_min_of_gamma_eq_zero (hs : 0 < s) (hu : 0 < u) :
    IsLyapunovStable (IsSolution s 0 u 0) (min 1 (u / s)) (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s 0 u 0) (min 1 (u / s))
        (Icc 0 1 ∩ Metric.ball (min 1 (u / s)) δ) := by
  have hus0 : 0 < u / s := div_pos hu hs
  rcases lt_or_ge u s with hus | hsu
  · have hlt : u / s < 1 := (div_lt_one hs).2 hus
    rw [min_eq_right hlt.le]
    have hpos : ∀ y ∈ Ioo (-1 : ℝ) (u / s), 0 < field s 0 u 0 y := fun y hy => by
      have : y * s < u := (lt_div_iff₀ hs).1 hy.2
      rw [field_zero_eq]
      nlinarith [hy.2]
    have hneg : ∀ y ∈ Ioo (u / s) 1, field s 0 u 0 y < 0 := fun y hy => by
      have : u < y * s := (div_lt_iff₀ hs).1 hy.1
      rw [field_zero_eq]
      nlinarith [hy.2]
    obtain ⟨h1, h2⟩ := isLyapunovStable_of_pos_of_neg (locallyLipschitz_field s 0 u 0)
      (a := u / s) (b := -1) (c := 1) (by linarith) hlt
      ((field_eq_zero_iff_of_gamma_eq_zero hs _).2 (Or.inr rfl)) hpos hneg (Icc 0 1)
    refine ⟨h1, 1 - u / s, by linarith, fun p hp hp0 => h2 p hp ⟨hp0.1, ?_⟩⟩
    have := hp0.2
    rw [Real.ball_eq_Ioo] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hle : 1 ≤ u / s := (one_le_div hs).2 hsu
    rw [min_eq_left hle]
    have hpos : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < field s 0 u 0 y := fun y hy => by
      have h1 : s * y < s := by nlinarith [hy.2]
      have h2 : field s 0 u 0 y = (1 - y) * (u - s * y) := by rw [field_zero_eq]; ring
      rw [h2]
      exact mul_pos (by linarith [hy.2]) (by linarith)
    obtain ⟨h1, h2⟩ := isLyapunovStable_of_pos_of_subset_Iic (locallyLipschitz_field s 0 u 0)
      (a := 1) (b := -1) (by norm_num) (field_zero_one s 0 u) hpos (D := Icc 0 1)
      (fun y hy => hy.2)
    refine ⟨h1, 1, one_pos, fun p hp hp0 => h2 p hp ⟨hp0.1, ?_⟩⟩
    have := hp0.2
    rw [Real.ball_eq_Ioo] at this
    exact show -1 < p 0 by linarith [this.1]

-- For `γ = 0 < s` and `u ≠ s`, the larger of the equilibria `1` and `u / s` is not Lyapunov
-- stable.
theorem not_isLyapunovStable_max_of_gamma_eq_zero (hs : 0 < s) (hus : u ≠ s) :
    ¬ IsLyapunovStable (IsSolution s 0 u 0) (max 1 (u / s)) univ := by
  rcases hus.lt_or_gt with hus | hsu
  · have hlt : u / s < 1 := (div_lt_one hs).2 hus
    rw [max_eq_left hlt.le]
    refine not_isLyapunovStable_of_neg (locallyLipschitz_field s 0 u 0) hlt
      (field_zero_one s 0 u) ((field_eq_zero_iff_of_gamma_eq_zero hs _).2 (Or.inr rfl))
      (fun y hy => ?_) (subset_univ _)
    have : u < y * s := (div_lt_iff₀ hs).1 hy.1
    rw [field_zero_eq]
    nlinarith [hy.2]
  · have hlt : 1 < u / s := (one_lt_div hs).2 hsu
    rw [max_eq_right hlt.le]
    refine not_isLyapunovStable_of_neg (locallyLipschitz_field s 0 u 0) hlt
      ((field_eq_zero_iff_of_gamma_eq_zero hs _).2 (Or.inr rfl)) (field_zero_one s 0 u)
      (fun y hy => ?_) (subset_univ _)
    have : y * s < u := (lt_div_iff₀ hs).1 hy.2
    rw [field_zero_eq]
    nlinarith [hy.1]

-- For `γ = 0 < s = u`, `F(y) = s (y - 1)²` does not change sign at its double zero `1`, and no
-- solution on `[0, ∞)` starts above `1`: those blow up in finite time.
theorem IsSolution.apply_zero_le_one_of_eq (hs : 0 < s) {y : ℝ → ℝ} (hy : IsSolution s 0 s 0 y) :
    y 0 ≤ 1 :=
  apply_zero_le_of_mul_sq_le hs (fun z _ => by rw [field_zero_eq]; nlinarith) hy

/-! ### Long-term behaviour for `γ > 0` -/

-- The regions `Θ₁`, `Θ₂ᵃ`, `Θ₂ᵇ`, `Θ₃` partition the parameters with `γ > 0`.
theorem theta_partition (hγ : 0 < γ) :
    (ThetaOne s γ u ∨ ThetaTwoA s γ u ∨ ThetaTwoB s γ u ∨ ThetaThree s γ u) ∧
      ¬ (ThetaOne s γ u ∧ ThetaTwoA s γ u) ∧ ¬ (ThetaOne s γ u ∧ ThetaTwoB s γ u) ∧
      ¬ (ThetaOne s γ u ∧ ThetaThree s γ u) ∧ ¬ (ThetaTwoA s γ u ∧ ThetaTwoB s γ u) ∧
      ¬ (ThetaTwoA s γ u ∧ ThetaThree s γ u) ∧ ¬ (ThetaTwoB s γ u ∧ ThetaThree s γ u) := by
  have hle := le_criticalRate (s := s) hγ
  have hlt : s < γ → s < criticalRate s γ := fun h => lt_criticalRate hγ h.ne
  unfold ThetaOne ThetaTwoA ThetaTwoB ThetaThree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy u (criticalRate s γ) with h | h | h
    · rcases lt_trichotomy u s with h' | h' | h'
      · exact Or.inr (Or.inl (Or.inl h'))
      · rcases lt_or_ge s γ with h'' | h''
        · exact Or.inr (Or.inl (Or.inr ⟨h', h''⟩))
        · exact Or.inl (Or.inr ⟨h'', h'.ge, h.le⟩)
      · rcases lt_or_ge s γ with h'' | h''
        · exact Or.inr (Or.inr (Or.inr ⟨h', h, h''⟩))
        · exact Or.inl (Or.inr ⟨h'', h'.le, h.le⟩)
    · rcases lt_or_ge s γ with h'' | h''
      · exact Or.inr (Or.inr (Or.inl ⟨h'', h⟩))
      · exact Or.inl (Or.inr ⟨h'', h ▸ hle, h.le⟩)
    · exact Or.inl (Or.inl h)
  · rintro ⟨h1 | ⟨h1a, h1b, h1c⟩, h2 | ⟨h2a, h2b⟩⟩ <;> linarith
  · rintro ⟨h1 | ⟨h1a, h1b, h1c⟩, h2a, h2b⟩ <;> linarith
  · rintro ⟨h1 | ⟨h1a, h1b, h1c⟩, h3a, h3b, h3c⟩ <;> linarith
  · rintro ⟨h2 | ⟨h2a, h2b⟩, h3a, h3b⟩
    · linarith
    · linarith [hlt h3a]
  · rintro ⟨h2 | ⟨h2a, h2b⟩, h3a, h3b, h3c⟩ <;> linarith
  · rintro ⟨⟨h2a, h2b⟩, h3a, h3b, h3c⟩
    linarith

-- A solution from `[0, 1]` with `F > 0` from its start to `1` tends to `1`.
private lemma tendsto_one_of_pos {y : ℝ → ℝ} (hy : IsSolution s γ u 0 y) (hy1 : y 0 ≤ 1)
    (hpos : ∀ z ∈ Ico (y 0) 1, 0 < field s γ u 0 z) : Tendsto y atTop (𝓝 1) :=
  (tendsto_of_forall_mem_Ico_pos (locallyLipschitz_field s γ u 0) hy hy1
    (field_zero_one s γ u) hpos).2.2

-- In `Θ₁`, `F > 0` on `(-∞, 1)`.
private lemma field_pos_of_thetaOne (hγ : 0 < γ) (h : ThetaOne s γ u) {z : ℝ} (hz1 : z < 1) :
    0 < field s γ u 0 z := by
  rw [field_zero_eq]
  rcases h with h | ⟨hγs, hsu, -⟩
  · exact mul_pos (by linarith) (quadratic_pos hγ h z)
  · have h1 : 0 < s - γ * z := by nlinarith
    have h2 : 0 < (1 - z) * (s - γ * z) := mul_pos (by linarith) h1
    have : γ * z ^ 2 - (γ + s) * z + u = (u - s) + (1 - z) * (s - γ * z) := by ring
    exact mul_pos (by linarith) (by linarith)

-- For `γ > 0` and `u ≤ u⋆`: from `y 0 ≤ ȳ₋ ≤ 1` the solution tends to `ȳ₋`.
private lemma tendsto_yMinus_of_le (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) {y : ℝ → ℝ}
    (hy : IsSolution s γ u 0 y) (hy0 : y 0 ≤ yMinus s γ u) (h1 : yMinus s γ u ≤ 1) :
    Tendsto y atTop (𝓝 (yMinus s γ u)) := by
  have hle := yMinus_le_yPlus (s := s) (u := u) hγ
  refine (tendsto_of_forall_mem_Ico_pos (locallyLipschitz_field s γ u 0) hy hy0
    ((field_eq_zero_iff_of_le hγ hu _).2 (Or.inr (Or.inl rfl))) fun z hz => ?_).2.2
  rw [field_zero_eq_mul hγ hu]
  have ha : 0 < γ * (1 - z) := mul_pos hγ (by linarith [hz.2])
  have hb : 0 < (z - yMinus s γ u) * (z - yPlus s γ u) :=
    mul_pos_of_neg_of_neg (by linarith [hz.2]) (by linarith [hz.2])
  nlinarith

-- For `γ > 0` and `u ≤ u⋆`: from `ȳ₋ < y 0 < min ȳ₊ 1` the solution tends to `ȳ₋`.
private lemma tendsto_yMinus_of_lt (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) {y : ℝ → ℝ}
    (hy : IsSolution s γ u 0 y) (hy0 : yMinus s γ u < y 0) (hy0' : y 0 < yPlus s γ u)
    (hy1 : y 0 < 1) : Tendsto y atTop (𝓝 (yMinus s γ u)) := by
  refine (tendsto_of_forall_mem_Ioc_neg (locallyLipschitz_field s γ u 0) hy hy0.le
    ((field_eq_zero_iff_of_le hγ hu _).2 (Or.inr (Or.inl rfl))) fun z hz => ?_).2.2
  rw [field_zero_eq_mul hγ hu]
  have ha : 0 < γ * (1 - z) := mul_pos hγ (by linarith [hz.2])
  have hb : (z - yMinus s γ u) * (z - yPlus s γ u) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hz.1]) (by linarith [hz.2])
  nlinarith

-- A solution started at an equilibrium stays there.
private lemma tendsto_of_field_eq_zero {y : ℝ → ℝ} (hy : IsSolution s γ u 0 y)
    (h : field s γ u 0 (y 0) = 0) : Tendsto y atTop (𝓝 (y 0)) :=
  (tendsto_of_forall_mem_Ico_pos (locallyLipschitz_field s γ u 0) hy le_rfl h
    fun _ hz => absurd hz.2 (not_lt.2 hz.1)).2.2

-- For `γ > 0` and `u ≤ u⋆`: from `ȳ₊ < y 0 ≤ 1` the solution tends to `1`.
private lemma tendsto_one_of_gt (hγ : 0 < γ) (hu : u ≤ criticalRate s γ) {y : ℝ → ℝ}
    (hy : IsSolution s γ u 0 y) (hy0 : yPlus s γ u < y 0) (hy1 : y 0 ≤ 1) :
    Tendsto y atTop (𝓝 1) := by
  have hle := yMinus_le_yPlus (s := s) (u := u) hγ
  refine tendsto_one_of_pos hy hy1 fun z hz => ?_
  rw [field_zero_eq_mul hγ hu]
  have ha : 0 < γ * (1 - z) := mul_pos hγ (by linarith [hz.2])
  have hb : 0 < (z - yMinus s γ u) * (z - yPlus s γ u) :=
    mul_pos (by linarith [hz.1]) (by linarith [hz.1])
  nlinarith

-- In `Θ₁` every solution from `[0, 1]` tends to `1`.
theorem tendsto_one_of_thetaOne (hγ : 0 < γ) (h : ThetaOne s γ u) {y : ℝ → ℝ}
    (hy : IsSolution s γ u 0 y) (hy0 : y 0 ∈ Icc (0 : ℝ) 1) : Tendsto y atTop (𝓝 1) :=
  tendsto_one_of_pos hy hy0.2 fun _ hz => field_pos_of_thetaOne hγ h hz.2

-- In `Θ₂ᵃ` a solution from `1` tends to `1`, one from `[0, 1)` to `ȳ₋`.
theorem tendsto_of_thetaTwoA (hγ : 0 < γ) (hs : 0 ≤ s) (h : ThetaTwoA s γ u) {y : ℝ → ℝ}
    (hy : IsSolution s γ u 0 y) :
    (y 0 = 1 → Tendsto y atTop (𝓝 1)) ∧ (y 0 < 1 → Tendsto y atTop (𝓝 (yMinus s γ u))) := by
  have hroots : yMinus s γ u < 1 ∧ 1 ≤ yPlus s γ u := by
    rcases h with h | ⟨hus, hsγ⟩
    · exact ⟨(yMinus_lt_one_lt_yPlus hγ h).1, (yMinus_lt_one_lt_yPlus hγ h).2.le⟩
    · exact ⟨(yMinus_lt_one_of_eq hsγ hus hs).1, (yMinus_lt_one_of_eq hsγ hus hs).2.ge⟩
  have hu : u ≤ criticalRate s γ := by
    rcases h with h | ⟨hus, -⟩
    · exact h.le.trans (le_criticalRate hγ)
    · exact hus.le.trans (le_criticalRate hγ)
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := tendsto_of_field_eq_zero hy (by rw [h1]; exact field_zero_one s γ u)
    rwa [h1] at this
  · rcases le_or_gt (y 0) (yMinus s γ u) with h2 | h2
    · exact tendsto_yMinus_of_le hγ hu hy h2 hroots.1.le
    · exact tendsto_yMinus_of_lt hγ hu hy h2 (h1.trans_le hroots.2) h1

-- In `Θ₂ᵇ ∪ Θ₃`, `ȳ₊` separates the basins of `ȳ₋` and `1`.
theorem tendsto_of_thetaTwoB_or_thetaThree (hγ : 0 < γ)
    (h : ThetaTwoB s γ u ∨ ThetaThree s γ u) {y : ℝ → ℝ} (hy : IsSolution s γ u 0 y)
    (hy0 : y 0 ∈ Icc (0 : ℝ) 1) :
    (y 0 < yPlus s γ u → Tendsto y atTop (𝓝 (yMinus s γ u))) ∧
      (y 0 = yPlus s γ u → Tendsto y atTop (𝓝 (yPlus s γ u))) ∧
      (yPlus s γ u < y 0 → Tendsto y atTop (𝓝 1)) := by
  have hsγ : s < γ := by rcases h with h | h; exacts [h.1, h.2.2]
  have hu : u ≤ criticalRate s γ := by rcases h with h | h; exacts [h.2.le, h.2.1.le]
  have hsu : s < u := by
    rcases h with h | h
    · rw [h.2]; exact lt_criticalRate hγ hsγ.ne
    · exact h.1
  have hp1 := yPlus_lt_one hγ hsγ hsu
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => tendsto_one_of_gt hγ hu hy h1 hy0.2⟩
  · rcases le_or_gt (y 0) (yMinus s γ u) with h2 | h2
    · exact tendsto_yMinus_of_le hγ hu hy h2 ((yMinus_le_yPlus hγ).trans hp1.le)
    · exact tendsto_yMinus_of_lt hγ hu hy h2 h1 (h1.trans hp1)
  · have := tendsto_of_field_eq_zero hy
      (by rw [h1]; exact (field_eq_zero_iff_of_le hγ hu _).2 (Or.inr (Or.inr rfl)))
    rwa [h1] at this

-- In `Θ₂ᵃ`, `ȳ₋ < 1`.
theorem yMinus_lt_one_of_thetaTwoA (hγ : 0 < γ) (hs : 0 ≤ s) (h : ThetaTwoA s γ u) :
    yMinus s γ u < 1 := by
  rcases h with h | ⟨hus, hsγ⟩
  · exact (yMinus_lt_one_lt_yPlus hγ h).1
  · exact (yMinus_lt_one_of_eq hsγ hus hs).1

-- In `Θ₂ᵇ ∪ Θ₃`, `0 < ȳ₋ ≤ ȳ₊ < 1`.
theorem roots_of_thetaTwoB_or_thetaThree (hγ : 0 < γ) (hs : 0 ≤ s) (hu : 0 < u)
    (h : ThetaTwoB s γ u ∨ ThetaThree s γ u) :
    0 < yMinus s γ u ∧ yMinus s γ u ≤ yPlus s γ u ∧ yPlus s γ u < 1 := by
  have hsγ : s < γ := by rcases h with h | h; exacts [h.1, h.2.2]
  have hsu : s < u := by
    rcases h with h | h
    · rw [h.2]; exact lt_criticalRate hγ hsγ.ne
    · exact h.1
  exact ⟨yMinus_pos hγ hs hu, yMinus_le_yPlus hγ, yPlus_lt_one hγ hsγ hsu⟩

/-! ### The limit `γ → 0` -/

-- As `γ → 0⁺`, `ȳ₋ → u / s` (`s > 0`).
theorem tendsto_yMinus_nhdsGT_zero (hs : 0 < s) (u : ℝ) :
    Tendsto (fun γ => yMinus s γ u) (𝓝[>] 0) (𝓝 (u / s)) := by
  set g : ℝ → ℝ := fun γ => 2 * u / (γ + s + √((γ + s) ^ 2 - 4 * u * γ))
  have hg : ContinuousAt g 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : √((0 + s) ^ 2 - 4 * u * 0) = s := by
      rw [zero_add, mul_zero, sub_zero, Real.sqrt_sq hs.le]
    rw [this]
    linarith
  have hg0 : g 0 = u / s := by
    simp only [g, zero_add, mul_zero, sub_zero, Real.sqrt_sq hs.le]
    field_simp
    ring
  have hD : ∀ᶠ γ in 𝓝 (0 : ℝ), 0 < (γ + s) ^ 2 - 4 * u * γ := by
    have hc : ContinuousAt (fun γ : ℝ => (γ + s) ^ 2 - 4 * u * γ) 0 := by fun_prop
    exact hc.eventually (lt_mem_nhds (by simpa using pow_pos hs 2))
  have heq : g =ᶠ[𝓝[>] 0] fun γ => yMinus s γ u := by
    filter_upwards [nhdsWithin_le_nhds hD, self_mem_nhdsWithin] with γ hγD hγ
    have hγ' : (0 : ℝ) < γ := hγ
    have hsq := Real.sq_sqrt hγD.le
    have hpos : 0 < γ + s + √((γ + s) ^ 2 - 4 * u * γ) := by
      positivity
    simp only [g, yMinus]
    rw [div_eq_div_iff hpos.ne' (by positivity)]
    linear_combination hsq
  rw [← hg0]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto).congr' heq

/-! ### The proposition and its corollary -/

/-- **Equilibria of the mutation–selection equation with pairwise interaction** (Baake, Cordero
and Hummel 2022; numbered as in arXiv:1812.00872v3). Let `s ≥ 0`, `γ ≥ 0` and `u > 0`, and write
`F = field s γ u ν₀`, `u⋆ = criticalRate s γ`, `ȳ₋ = yMinus s γ u` and `ȳ₊ = yPlus s γ u`.

1. For every `ν₀ ∈ [0, 1]` and `y₀ ∈ [0, 1]` the equation `y' = F(y)` has a solution on `[0, ∞)`
   with `y(0) = y₀`; any two such solutions agree on `[0, ∞)`, and they stay in `[0, 1]`.
2. `F(y) = y (m₁ - w̄) + u ν₁ (1 - y) - u ν₀ y` for every `y`, where `m₁` is the marginal fitness
   of allele `1` and `w̄` the mean fitness under Hardy–Weinberg proportions `(1 - y, y)` with the
   genotype fitnesses `w₀₀ = 1 + 2s + γ`, `w₀₁ = w₁₀ = 1 + s`, `w₁₁ = 1` (Remark 2.1).
3. For `ν₀ = 0`, `F(y) = (1 - y) (γ y² - (γ + s) y + u)`; for `γ > 0` the discriminant
   `(γ + s)² - 4 u γ` of the quadratic factor vanishes exactly when `u = u⋆`.

Equilibria for `ν₀ = 0` (Proposition 2.3 as far as the page states it, not the source's Table 1).
Here "stable" means that a solution on `[0, ∞)` exists from every starting value and that the
equilibrium is Lyapunov stable and attracts every solution that starts within some `δ > 0`;
"stable in `[0, 1]`" means Lyapunov stable and attracting for the solutions starting in `[0, 1]`,
which exist by item 1; "unstable" means not stable.

4. If `γ = s = 0`, `1` is the only equilibrium, and it is stable.
5. If `γ = 0 < s`, the equilibria are `1` and `u / s`; the smaller is stable in `[0, 1]`, and
   the larger is unstable: if `u ≠ s` it is not even Lyapunov stable, and if `u = s`, so that both
   are `1`, no solution on `[0, ∞)` starts above `1` (the source's proof calls `1` unstable in `ℝ`
   there).
6. If `γ > 0` and `u > u⋆`, `1` is the only equilibrium, and it is stable.
7. If `γ > 0` and `u ≤ u⋆`, the equilibria are `1`, `ȳ₋` and `ȳ₊`.

Long-term behaviour for `γ > 0` and `ν₀ = 0` (Corollary 2.4), for every solution `y` with
`y(0) ∈ [0, 1]`:

8. exactly one of the regions `Θ₁`, `Θ₂ᵃ`, `Θ₂ᵇ`, `Θ₃` (eq. (2.3)) contains `(u, s, γ)`;
9. in `Θ₁`, `y(t) → 1`: the fit type goes extinct;
10. in `Θ₂ᵃ`, `ȳ₋ < 1`, `y(t) → 1` if `y(0) = 1`, and `y(t) → ȳ₋` if `y(0) < 1`: the fit type
    persists from any positive frequency `1 - y(0)`;
11. in `Θ₂ᵇ ∪ Θ₃`, `0 < ȳ₋ ≤ ȳ₊ < 1`, and `y(t) → ȳ₋` if `y(0) < ȳ₊`, `y(t) → ȳ₊` if
    `y(0) = ȳ₊`, and `y(t) → 1` if `y(0) > ȳ₊`: bistability, in which a rare fit type
    (`y(0) > ȳ₊`) goes extinct.

12. If `s > 0`, then `ȳ₋ → u / s` as `γ → 0⁺` (Proposition 3.1). -/
theorem equilibria_and_convergence (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hu : 0 < u) :
    (∀ ν₀ ∈ Icc (0 : ℝ) 1, ∀ y₀ ∈ Icc (0 : ℝ) 1,
      (∃ y, IsSolution s γ u ν₀ y ∧ y 0 = y₀) ∧
      ∀ y z, IsSolution s γ u ν₀ y → IsSolution s γ u ν₀ z → y 0 = y₀ → z 0 = y₀ →
        ∀ t, 0 ≤ t → y t = z t ∧ y t ∈ Icc 0 1) ∧
    (∀ ν₀ y, field s γ u ν₀ y =
      y * (marginalFitness ![1 - y, y] (genotypeFitness s γ) 1 -
        diploidMeanFitness ![1 - y, y] (genotypeFitness s γ)) +
        u * (1 - ν₀) * (1 - y) - u * ν₀ * y) ∧
    (∀ y, field s γ u 0 y = (1 - y) * (γ * y ^ 2 - (γ + s) * y + u)) ∧
    (0 < γ → ((γ + s) ^ 2 - 4 * u * γ = 0 ↔ u = criticalRate s γ)) ∧
    (γ = 0 → s = 0 → (∀ y, field s γ u 0 y = 0 ↔ y = 1) ∧
      (∀ y₀, ∃ y, IsSolution s γ u 0 y ∧ y 0 = y₀) ∧
      IsLyapunovStable (IsSolution s γ u 0) 1 univ ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) 1 (Metric.ball 1 δ)) ∧
    (γ = 0 → 0 < s → (∀ y, field s γ u 0 y = 0 ↔ y = 1 ∨ y = u / s) ∧
      (IsLyapunovStable (IsSolution s γ u 0) (min 1 (u / s)) (Icc 0 1) ∧
        ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) (min 1 (u / s))
          (Icc 0 1 ∩ Metric.ball (min 1 (u / s)) δ)) ∧
      ¬ ((∀ y₀, ∃ y, IsSolution s γ u 0 y ∧ y 0 = y₀) ∧
        IsLyapunovStable (IsSolution s γ u 0) (max 1 (u / s)) univ ∧
        ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) (max 1 (u / s))
          (Metric.ball (max 1 (u / s)) δ)) ∧
      (u ≠ s → ¬ IsLyapunovStable (IsSolution s γ u 0) (max 1 (u / s)) univ) ∧
      (u = s → ∀ y, IsSolution s γ u 0 y → y 0 ≤ 1)) ∧
    (0 < γ → criticalRate s γ < u → (∀ y, field s γ u 0 y = 0 ↔ y = 1) ∧
      (∀ y₀, ∃ y, IsSolution s γ u 0 y ∧ y 0 = y₀) ∧
      IsLyapunovStable (IsSolution s γ u 0) 1 univ ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution s γ u 0) 1 (Metric.ball 1 δ)) ∧
    (0 < γ → u ≤ criticalRate s γ →
      ∀ y, field s γ u 0 y = 0 ↔ y = 1 ∨ y = yMinus s γ u ∨ y = yPlus s γ u) ∧
    (0 < γ →
      ((ThetaOne s γ u ∨ ThetaTwoA s γ u ∨ ThetaTwoB s γ u ∨ ThetaThree s γ u) ∧
        ¬ (ThetaOne s γ u ∧ ThetaTwoA s γ u) ∧ ¬ (ThetaOne s γ u ∧ ThetaTwoB s γ u) ∧
        ¬ (ThetaOne s γ u ∧ ThetaThree s γ u) ∧ ¬ (ThetaTwoA s γ u ∧ ThetaTwoB s γ u) ∧
        ¬ (ThetaTwoA s γ u ∧ ThetaThree s γ u) ∧ ¬ (ThetaTwoB s γ u ∧ ThetaThree s γ u)) ∧
      (ThetaOne s γ u → ∀ y, IsSolution s γ u 0 y → y 0 ∈ Icc (0 : ℝ) 1 →
        Tendsto y atTop (𝓝 1)) ∧
      (ThetaTwoA s γ u → yMinus s γ u < 1 ∧ ∀ y, IsSolution s γ u 0 y → y 0 ∈ Icc (0 : ℝ) 1 →
        (y 0 = 1 → Tendsto y atTop (𝓝 1)) ∧
        (y 0 < 1 → Tendsto y atTop (𝓝 (yMinus s γ u)))) ∧
      (ThetaTwoB s γ u ∨ ThetaThree s γ u →
        (0 < yMinus s γ u ∧ yMinus s γ u ≤ yPlus s γ u ∧ yPlus s γ u < 1) ∧
        ∀ y, IsSolution s γ u 0 y → y 0 ∈ Icc (0 : ℝ) 1 →
        (y 0 < yPlus s γ u → Tendsto y atTop (𝓝 (yMinus s γ u))) ∧
        (y 0 = yPlus s γ u → Tendsto y atTop (𝓝 (yPlus s γ u))) ∧
        (yPlus s γ u < y 0 → Tendsto y atTop (𝓝 1)))) ∧
    (0 < s → Tendsto (fun γ' => yMinus s γ' u) (𝓝[>] 0) (𝓝 (u / s))) := by
  refine ⟨fun ν₀ hν₀ y₀ hy₀ => ⟨?_, ?_⟩, field_eq_diploid s γ u, field_zero_eq s γ u,
    fun h => discriminant_eq_zero_iff h, fun h0 hs0 => ?_, fun h0 hs0 => ?_,
    fun hγ0 hu' => ⟨field_eq_zero_iff_of_lt hγ0 hu', stable_one_of_lt hγ0 hu'⟩,
    fun hγ0 hu' => field_eq_zero_iff_of_le hγ0 hu', fun hγ0 => ⟨theta_partition hγ0,
      fun h y hy hy0 => tendsto_one_of_thetaOne hγ0 h hy hy0,
      fun h => ⟨yMinus_lt_one_of_thetaTwoA hγ0 hs h,
        fun y hy _ => tendsto_of_thetaTwoA hγ0 hs h hy⟩,
      fun h => ⟨roots_of_thetaTwoB_or_thetaThree hγ0 hs hu h,
        fun y hy hy0 => tendsto_of_thetaTwoB_or_thetaThree hγ0 h hy hy0⟩⟩,
    fun hs0 => tendsto_yMinus_nhdsGT_zero hs0 u⟩
  · obtain ⟨y, hy, hy0, -⟩ := exists_isSolution (s := s) (γ := γ) hu.le hν₀ hy₀
    exact ⟨y, hy, hy0⟩
  · intro y z hy hz hy0 hz0 t ht
    exact ⟨hy.eqOn hz (hy0.trans hz0.symm) ht, hy.mem_Icc hu.le hν₀ (hy0 ▸ hy₀) ht⟩
  · subst h0 hs0
    exact ⟨field_eq_zero_iff_of_zero_zero hu.ne', stable_one_of_zero_zero hu⟩
  · subst h0
    have hle : u = s → ∀ y, IsSolution s 0 u 0 y → y 0 ≤ 1 := fun hus y hy => by
      subst hus
      exact hy.apply_zero_le_one_of_eq hs0
    refine ⟨field_eq_zero_iff_of_gamma_eq_zero hs0, stable_min_of_gamma_eq_zero hs0 hu,
      fun h => ?_, not_isLyapunovStable_max_of_gamma_eq_zero hs0, hle⟩
    obtain ⟨hex, hst, -⟩ := h
    rcases eq_or_ne u s with hus | hus
    · obtain ⟨y, hy, hy0⟩ := hex 2
      have := hle hus y hy
      linarith
    · exact not_isLyapunovStable_max_of_gamma_eq_zero hs0 hus hst

end Domains.Biology.PopulationGenetics.MutationSelectionInteraction
