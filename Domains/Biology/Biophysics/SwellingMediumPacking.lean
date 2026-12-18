/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Packing equilibrium of an incompressible swelling medium under confinement

A swelling medium is made of particles that cannot overlap. In the continuum description `n x ≥ 0`
is the particle density on `ℝ^d` and `τ x > 0` the local particle volume, so that non-overlap
reads `n τ ≤ 1`. The particles feel the effective confining potential `W`, and the equilibrium
minimises the confinement energy `∫ W n` among the densities with `n ≥ 0`, `n τ ≤ 1` and
`∫ n = N` particles. The candidate minimiser is the saturated packing state `τ⁻¹` on the sublevel
set `{W ≤ U}` of the potential, with the threshold `U` chosen so that this set holds `N` particles.

## Main definitions

* `IsFeasible τ N n`: the density `n` is admissible.
* `energy W n`: the confinement energy `∫ W n`, in `[0, ∞]`.
* `sublevelMass W τ u`: the number of particles `∫_{W ≤ u} τ⁻¹` that fit in the sublevel set.
* `saturated W τ U`: the saturated packing state of the threshold `U`.
* `Assumptions W τ N`: the hypotheses of the equilibrium theorem.

## Main results

* `saturated_isFeasible`: for a threshold with `sublevelMass W τ U = N` the saturated packing state
  is admissible.
* `bangBang_of_ae_eq_saturated`: a density equal almost everywhere to the saturated packing state
  is bang-bang: `n τ = 1` or `n = 0` almost everywhere.

## References

* P. Degond, M. A. Ferreira, S. Merino-Aceituno and M. Nahon, *A new continuum theory for
  incompressible swelling materials*, Multiscale Modeling & Simulation 18 (2020); preprint
  arXiv:1707.02166v2, whose numbering is used: Section 3, Theorem 3.1 and Lemma 3.2.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.Biophysics.SwellingMediumPacking

variable {d : ℕ}

/-- The density `n` is **admissible** for the local particle volume `τ` and the number `N` of
particles: it is measurable, nonnegative, satisfies the volume exclusion constraint `n τ ≤ 1` and
has the total mass `∫ n = N`, all almost everywhere.

Source: Degond et al. (2020), Section 3, the minimisation problem (3.1). -/
structure IsFeasible (τ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable n
  /-- The density is nonnegative. -/
  nonneg : ∀ᵐ x, 0 ≤ n x
  /-- The volume exclusion constraint `n τ ≤ 1`. -/
  volumeExclusion : ∀ᵐ x, n x * τ x ≤ 1
  /-- The density is integrable. -/
  integrable : Integrable n
  /-- The total number of particles is `N`. -/
  mass : ∫ x, n x = N

/-- The **confinement energy** `∫ W n` of a density `n` in the effective potential `W`, with
values in `[0, ∞]`.

Source: Degond et al. (2020), Section 3, the energy `F[n]`. -/
noncomputable def energy (W : EuclideanSpace ℝ (Fin d) → ℝ) (n : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (W x * n x)

/-- The **sublevel mass** `P(u) = ∫_{W ≤ u} τ⁻¹`: the number of particles that the sublevel set
`{W ≤ u}` holds when it is packed.

Source: Degond et al. (2020), Section 3, the function `P`. -/
noncomputable def sublevelMass (W τ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | W x ≤ u}, ENNReal.ofReal (τ x)⁻¹

/-- The **saturated packing state** of the threshold `U`: `τ⁻¹` on the sublevel set `{W ≤ U}` and
`0` outside.

Source: Degond et al. (2020), Section 3, the state (2.13). -/
noncomputable def saturated (W τ : EuclideanSpace ℝ (Fin d) → ℝ) (U : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  {x | W x ≤ U}.indicator fun x => (τ x)⁻¹

open scoped ContDiff

/-- The **assumptions** of the equilibrium theorem on the effective potential `W`, the local
particle volume `τ` and the number `N` of particles: `W` and `τ⁻¹` are smooth, `W ≥ 0`,
`0 < τ`, the level sets `{W = u}` for `u > 0` are compact with positive `(d - 1)`-dimensional
measure, `0` is the only critical point of `W` and `W 0 = 0`, `W x → ∞` as `‖x‖ → ∞`, `N > 0` and
the packing density `τ⁻¹` holds more than `N` particles: `∫ τ⁻¹ > N`. (The finiteness of
`|∇W|` of the source is automatic for a smooth real function.)

Source: Degond et al. (2020), Section 3, Theorem 3.1, hypotheses (i)–(viii), with the level sets
of positive value as the page states. -/
structure Assumptions (W τ : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ) : Prop where
  /-- `W` is smooth. -/
  W_smooth : ContDiff ℝ ∞ W
  /-- `τ⁻¹` is smooth. -/
  τ_inv_smooth : ContDiff ℝ ∞ fun x => (τ x)⁻¹
  /-- `W` is nonnegative. -/
  W_nonneg : ∀ x, 0 ≤ W x
  /-- The local particle volume is positive. -/
  τ_pos : ∀ x, 0 < τ x
  /-- The level sets of positive value are compact with positive `(d - 1)`-dimensional measure. -/
  level_sets : ∀ u : ℝ, 0 < u →
    IsCompact {x | W x = u} ∧ 0 < μH[(d : ℝ) - 1] {x | W x = u}
  /-- `0` is the only critical point of `W`. -/
  critical : ∀ x, fderiv ℝ W x = 0 → x = 0
  /-- `W 0 = 0`. -/
  W_zero : W 0 = 0
  /-- `W x → ∞` as `‖x‖ → ∞`. -/
  coercive : Tendsto W (cocompact _) atTop
  /-- There is a positive number of particles. -/
  N_pos : 0 < N
  /-- The packing density holds more than `N` particles. -/
  room : ENNReal.ofReal N < ∫⁻ x, ENNReal.ofReal (τ x)⁻¹

variable {W τ : EuclideanSpace ℝ (Fin d) → ℝ} {U N : ℝ}

theorem saturated_nonneg (hτ : ∀ x, 0 < τ x) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ saturated W τ U x := by
  unfold saturated
  by_cases h : x ∈ {x | W x ≤ U}
  · rw [indicator_of_mem h]
    exact (inv_pos.2 (hτ x)).le
  · rw [indicator_of_notMem h]

theorem saturated_mul_tau_le_one (hτ : ∀ x, 0 < τ x) (x : EuclideanSpace ℝ (Fin d)) :
    saturated W τ U x * τ x ≤ 1 := by
  unfold saturated
  by_cases h : x ∈ {x | W x ≤ U}
  · rw [indicator_of_mem h, inv_mul_cancel₀ (hτ x).ne']
  · rw [indicator_of_notMem h]
    norm_num

/-- **The saturated packing state is admissible** when its threshold makes the sublevel set hold
exactly `N` particles: `sublevelMass W τ U = N`.

Source: Degond et al. (2020), Section 3, Theorem 3.1 (derived here). -/
theorem saturated_isFeasible (hW : Measurable W) (hτ : ∀ x, 0 < τ x) (hτm : Measurable τ)
    (hN : 0 ≤ N) (hP : sublevelMass W τ U = ENNReal.ofReal N) :
    IsFeasible τ N (saturated W τ U) := by
  have hset : MeasurableSet {x | W x ≤ U} := measurableSet_le hW measurable_const
  have hmeas : Measurable (saturated W τ U) := by
    unfold saturated
    exact (hτm.inv).indicator hset
  have hlint : ∫⁻ x, ENNReal.ofReal (saturated W τ U x) = ENNReal.ofReal N := by
    rw [← hP]
    unfold sublevelMass saturated
    rw [← lintegral_indicator hset]
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ {x | W x ≤ U} <;> simp [indicator, h]
  have hint : Integrable (saturated W τ U) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have : ∫⁻ x, ‖saturated W τ U x‖ₑ = ENNReal.ofReal N := by
      rw [← hlint]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal (saturated_nonneg hτ x)]
    change ∫⁻ x, ‖saturated W τ U x‖ₑ < ⊤
    rw [this]
    exact ENNReal.ofReal_lt_top
  refine ⟨hmeas, Filter.Eventually.of_forall (saturated_nonneg hτ),
    Filter.Eventually.of_forall (saturated_mul_tau_le_one hτ), hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (saturated_nonneg hτ))
    hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal hN]

/-- **A density equal almost everywhere to the saturated packing state is bang-bang**: almost
everywhere, `n τ = 1` or `n = 0`.

Source: Degond et al. (2020), Section 3, Lemma 3.2 (derived here for the saturated state). -/
theorem bangBang_of_ae_eq_saturated (hτ : ∀ x, 0 < τ x)
    {n : EuclideanSpace ℝ (Fin d) → ℝ} (h : n =ᵐ[volume] saturated W τ U) :
    ∀ᵐ x, n x * τ x = 1 ∨ n x = 0 := by
  filter_upwards [h] with x hx
  rw [hx]
  unfold saturated
  by_cases hm : x ∈ {x | W x ≤ U}
  · rw [indicator_of_mem hm]
    exact Or.inl (inv_mul_cancel₀ (hτ x).ne')
  · rw [indicator_of_notMem hm]
    exact Or.inr rfl

end Domains.Biology.Biophysics.SwellingMediumPacking
