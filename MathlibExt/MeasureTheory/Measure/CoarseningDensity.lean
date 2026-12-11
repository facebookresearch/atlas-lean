/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Changing the σ-algebra can change the Radon–Nikodym derivative

On the trivial σ-algebra only the total masses are visible. On the discrete two-point space,
counting measure distinguishes the two values of a point-mass density even up to null sets.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **On the trivial σ-algebra the density is the ratio of the total masses.**
Let $\mu$ be a finite measure and $\nu$ a measure on the same measurable space. Restrict both
to the σ-algebra consisting of the empty set and the whole space. The Radon–Nikodym derivative
after restriction equals $\nu(X)/\mu(X)$ almost everywhere for the restricted $\mu$. If
$\mu=0$, this equality is vacuous; it does not assert absolute continuity of $\nu$.

Source: derived here. A change of density on passing to a smaller σ-algebra is posed as an
exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §13.4,
Exercise 13.14, p. 118, https://bass.math.uconn.edu/. -/
theorem rnDeriv_trim_bot_ae_eq_mass_ratio {X : Type*} [m : MeasurableSpace X]
    (ν μ : Measure X) [IsFiniteMeasure μ] :
    let h : (⊥ : MeasurableSpace X) ≤ m := bot_le
    (ν.trim h).rnDeriv (μ.trim h) =ᵐ[μ.trim h] fun _ ↦ ν univ / μ univ := by
  let h : (⊥ : MeasurableSpace X) ≤ m := bot_le
  change (ν.trim h).rnDeriv (μ.trim h) =ᵐ[μ.trim h] _
  by_cases hμ : μ = 0
  · subst μ
    simp [Filter.EventuallyEq]
  let c := ν univ / μ univ
  have he : ν.trim h = (μ.trim h).withDensity (fun _ ↦ c) := by
    rw [withDensity_const]
    apply @Measure.ext X ⊥
    intro s hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · rw [trim_measurableSet_eq h MeasurableSet.univ, smul_apply, smul_eq_mul,
        trim_measurableSet_eq h MeasurableSet.univ]
      exact (ENNReal.div_mul_cancel (measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)).symm
  rw [he]
  exact (μ.trim h).rnDeriv_withDensity measurable_const

local notation "coarsen" => (bot_le : (⊥ : MeasurableSpace Bool) ≤ ⊤)

/-- **Coarsening the σ-algebra changes a two-point density at both points.**
Let $\mu$ be counting measure on the discrete two-point space and let $\nu$ put one unit of
mass at the point labeled true. These measures are finite and $\nu\ll\mu$. On the full
σ-algebra the density is one at true and zero at false. On the trivial σ-algebra it is
one half at both points, so the densities disagree even up to $\mu$-null sets.

Source: the counterexample is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §13.4, Exercise 13.14, p. 118, https://bass.math.uconn.edu/.
The hint on p. 436 groups four points into two pairs. The two-point example and the displayed
values for these measures are derived here. -/
theorem dirac_count_density_changes_on_coarsening :
    let μ : Measure Bool := count
    let ν := dirac true
    ν ≪ μ ∧ (∀ x, ν.rnDeriv μ x = if x = true then 1 else 0) ∧
      (∀ x, (ν.trim coarsen).rnDeriv (μ.trim coarsen) x = 1 / 2) ∧
      ¬(ν.rnDeriv μ =ᵐ[μ] (ν.trim coarsen).rnDeriv (μ.trim coarsen)) := by
  let μ : Measure Bool := count
  let ν := dirac true
  let w := ({true} : Set Bool).indicator (1 : Bool → ℝ≥0∞)
  have he : μ.withDensity w = ν := by
    rw [show w = ({true} : Set Bool).indicator 1 from rfl,
      withDensity_indicator_one (measurableSet_singleton true), restrict_singleton]
    simp [μ, ν]
  have hd : ∀ x, ν.rnDeriv μ x = if x = true then 1 else 0 := by
    have hw := μ.rnDeriv_withDensity (f := w) (measurable_one.indicator (measurableSet_singleton _))
    rw [he] at hw
    intro x
    simpa only [w, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply] using
      ae_count_iff.mp hw x
  have hmass : μ univ = 2 := by
    change (count : Measure Bool) univ = 2
    rw [count_univ, ENat.card_eq_coe_fintype_card]
    norm_num
  have hc : ∀ x, (ν.trim coarsen).rnDeriv (μ.trim coarsen) x = 1 / 2 := by
    have ht := ae_eq_of_ae_eq_trim (rnDeriv_trim_bot_ae_eq_mass_ratio ν μ)
    intro x
    simpa only [hmass, show ν univ = 1 from measure_univ] using ae_count_iff.mp ht x
  have hac : ν ≪ μ := by rw [← he]; exact withDensity_absolutelyContinuous μ w
  refine ⟨hac, hd, hc, fun hh ↦ ?_⟩
  have hx := ae_count_iff.mp hh false
  rw [hd, hc] at hx
  have hzero : (0 : ℝ≥0∞) = 1 / 2 := by simpa only [Bool.false_eq_true, ite_false] using hx
  exact (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩) hzero.symm

end MeasureTheory.Measure
