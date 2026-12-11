/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A rotating density whose variation no countable partition attains

A rotating complex phase has unit magnitude but only countably many preimages of any one
value. Strict convexity therefore gives a strict integral triangle inequality on every set
of positive length, and one strict term suffices in a countable disjoint sum.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace MeasureTheory

attribute [local instance] Measure.Subtype.measureSpace

private instance finiteIntervalVolume (t : ℝ) : IsFiniteMeasure (volume : Measure (Icc 0 t)) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩

/-- **The complex measure with rotating unit density on a closed interval.**
On $[0,t]$ with its Borel sets and restricted Lebesgue measure $\lambda$, define $\nu_t$ by
$\nu_t(A)=\int_A e^{ix}\,d\lambda(x)$ for Borel $A$. Its density is
$e^{ix}=\cos x+i\sin x$. The interval is empty for $t<0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 8,
p. 266, https://measure.axler.net/; the book uses $t>0$. -/
@[expose] noncomputable def rotatingPhaseMeasure (t : ℝ) : ComplexMeasure (Icc 0 t) :=
  volume.withDensityᵥ (fun x : Icc 0 t ↦ circleMap 0 1 x.val)

private lemma phase_integrable (t : ℝ) : Integrable (fun x : Icc 0 t ↦ circleMap 0 1 x.val) :=
  Integrable.of_bound (C := 1) (by unfold circleMap; fun_prop) (ae_of_all _ fun x ↦ by simp)

/-- **The variation of the rotating measure is length.**
For $t>0$ let $\nu_t$ be the complex measure with density $e^{ix}$ relative to length on
$[0,t]$. Its variation equals length on that interval, and its total variation norm
$|\nu_t|([0,t])$ equals $t$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 8(a),
p. 266, and 9.15, p. 263, https://measure.axler.net/; the identity on every measurable set
is derived here using the unit modulus of the density. -/
theorem rotatingPhaseMeasure_variation {t : ℝ} (ht : 0 < t) :
    (rotatingPhaseMeasure t).variation = volume ∧
      (rotatingPhaseMeasure t).variation.real univ = t := by
  have he : (rotatingPhaseMeasure t).variation = volume := by
    rw [rotatingPhaseMeasure, Measure.variation_withDensityᵥ (phase_integrable t)]
    simp [circleMap_zero]
  refine ⟨he, ?_⟩
  rw [he, Measure.real, Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.le]

private lemma phase_fiber_null (t : ℝ) (c : ℂ) :
    volume {x : Icc 0 t | circleMap 0 1 x.val = c} = 0 := by
  rw [← volume_image_subtype_coe measurableSet_Icc]
  refine measure_mono_null ?_
    (((countable_singleton c).preimage_circleMap 0 one_ne_zero).measure_zero _)
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- **The magnitude of rotating mass on a set of positive length is strictly below its length.**
On $[0,t]$ let $\nu_t=e^{ix}\,d\lambda(x)$ with $\lambda$ restricted Lebesgue measure. For
every Borel set $S$ of positive length in that interval, $|\nu_t(S)|<\lambda(S)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 8(b),
p. 266, https://measure.axler.net/; the strict local bound is derived here from strict
convexity and the null level sets of the phase. -/
theorem norm_rotatingPhaseMeasure_lt_length {t : ℝ} {S : Set (Icc 0 t)}
    (hS : MeasurableSet S) (hp : volume S ≠ 0) : ‖rotatingPhaseMeasure t S‖ < volume.real S := by
  rw [rotatingPhaseMeasure, withDensityᵥ_apply (phase_integrable t) hS]
  let f := fun x : Icc 0 t ↦ circleMap 0 1 x.val
  have hb : ∀ᵐ x ∂volume.restrict S, ‖f x‖ ≤ (1 : ℝ) := ae_of_all _ fun x ↦ by simp [f]
  rcases ae_eq_const_or_norm_setIntegral_lt_of_norm_le_const (measure_ne_top _ S) hb with he | h
  · let c := ⨍ x in S, f x
    have hn : ∀ᵐ x ∂volume, f x ≠ c := measure_eq_zero_iff_ae_notMem.mp (phase_fiber_null t c)
    have : NeZero (volume.restrict S) := ⟨fun heq ↦ hp (Measure.restrict_eq_zero.mp heq)⟩
    obtain ⟨x, hx, hx'⟩ := (he.and (ae_restrict_of_ae hn)).exists
    exact False.elim (hx' hx)
  · simpa only [mul_one] using h

/-- **Every countable disjoint family falls strictly short of the rotating variation norm.**
For $t>0$ put $d\nu_t=e^{ix}\,d\lambda(x)$ on $[0,t]$ with Lebesgue measure $\lambda$.
If the Borel sets $E_0,E_1,\ldots$ in the interval are pairwise disjoint, then
$\sum_n|\nu_t(E_n)|$ converges and is strictly smaller than $t$. The sets need not cover
the interval.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9A, Exercise 8(b),
p. 266, https://measure.axler.net/. -/
theorem rotatingPhaseMeasure_tsum_lt {t : ℝ} (ht : 0 < t) (E : ℕ → Set (Icc 0 t))
    (hm : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Disjoint on E)) :
    Summable (fun n ↦ ‖rotatingPhaseMeasure t (E n)‖) ∧
      (∑' n, ‖rotatingPhaseMeasure t (E n)‖) < t := by
  obtain ⟨hv, htotal⟩ := rotatingPhaseMeasure_variation ht
  have hmass := measure_iUnion (μ := volume) hd hm
  have hsum : Summable (fun n ↦ volume.real (E n)) :=
    ENNReal.summable_toReal (hmass ▸ measure_ne_top volume (⋃ n, E n))
  have hle (n : ℕ) : ‖rotatingPhaseMeasure t (E n)‖ ≤ volume.real (E n) := by
    rw [← hv]
    exact (rotatingPhaseMeasure t).norm_measure_le_variation (by rw [hv]; finiteness)
  have hnorm := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hle hsum
  refine ⟨hnorm, ?_⟩
  by_cases h : ∃ i, volume (E i) ≠ 0
  · obtain ⟨i, hi⟩ := h
    calc
      _ < ∑' n, volume.real (E n) :=
        hnorm.tsum_lt_tsum hle (norm_rotatingPhaseMeasure_lt_length (hm i) hi) hsum
      _ = volume.real (⋃ n, E n) := by
        rw [Measure.real, hmass, ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top volume (E n))]
        rfl
      _ ≤ volume.real (univ : Set (Icc 0 t)) := measureReal_mono (subset_univ _)
      _ = t := hv ▸ htotal
  · push Not at h
    have hz (n : ℕ) : ‖rotatingPhaseMeasure t (E n)‖ = 0 :=
      le_antisymm (by simpa [Measure.real, h n] using hle n) (norm_nonneg _)
    simpa only [hz, tsum_zero] using ht

end MeasureTheory
