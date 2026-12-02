/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hadamard's lemma

Let `f : E → F` be a `C¹` map between real normed spaces (with `F` complete) on an open convex
set `s` containing `a`. For `x ∈ s` the fundamental theorem of calculus along the segment from
`a` to `x` gives

`f x = f a + (∫ t in 0..1, fderiv ℝ f (a + t • (x - a))) (x - a)`.

The integral `segmentAverageFDeriv f a x`, the average of the derivative of `f` along that
segment, equals `fderiv ℝ f a` at `x = a`, and it is `Cⁿ` in `x` on `s` when `f` is `Cⁿ⁺¹`
there. Expanding `x - a` in a finite basis `b` of `E` gives the classical form of the lemma:
`f x = f a + ∑ i, (b.repr (x - a) i) • g i x` with `Cⁿ` maps `g i` satisfying
`g i a = fderiv ℝ f a (b i)`.

This is the first-order case of Taylor's formula with integral remainder; Mathlib's
`map_add_eq_sum_add_integral_iteratedFDeriv` gives the higher-order expansions at a single point,
without the smoothness of the remainder coefficients in `x`.

## Main declarations

* `segmentAverageFDeriv f a x`: the integral `∫ t in 0..1, fderiv ℝ f (a + t • (x - a))`.
* `Convex.eq_add_segmentAverageFDeriv_apply_sub`: `f x = f a + segmentAverageFDeriv f a x (x - a)`.
* `ContDiffOn.segmentAverageFDeriv`: smoothness of `segmentAverageFDeriv f a` on `s`.
* `Convex.exists_contDiffOn_eq_add_apply_sub`, `Convex.exists_contDiffOn_eq_add_sum_basis`:
  the packaged coordinate-free and basis forms of Hadamard's lemma.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem C.15 (Taylor's theorem),
  first-order case; its second-order case is used in the proof of Proposition 3.2.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set
open scoped ContDiff Interval

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The average of the derivative of `f : E → F` (for real normed spaces `E` and `F`) along the
segment from `a` to `x`, that is, the Bochner integral `∫ t in 0..1, fderiv ℝ f (a + t • (x - a))`
of continuous linear maps `E →L[ℝ] F`. Being a Bochner integral, it is `0` when the integrand is
not integrable. -/
def segmentAverageFDeriv (f : E → F) (a x : E) : E →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (a + t • (x - a))

variable [CompleteSpace F] {f : E → F} {s : Set E} {a x : E}

/-- For a map `f : E → F` from a real normed space to a complete real normed space, the average
of the derivative of `f` along the (constant) segment from `a` to `a` is the derivative of `f`
at `a`. -/
@[simp]
theorem segmentAverageFDeriv_self (f : E → F) (a : E) :
    segmentAverageFDeriv f a a = fderiv ℝ f a := by
  simp [segmentAverageFDeriv]

private theorem segment_mem (hs : Convex ℝ s) (ha : a ∈ s) (hx : x ∈ s) {t : ℝ}
    (ht : t ∈ [[(0 : ℝ), 1]]) : a + t • (x - a) ∈ s := by
  rw [uIcc_of_le zero_le_one] at ht
  exact hs.add_smul_sub_mem ha hx ht

/-- **Hadamard's lemma**, integral form. Let `E` be a real normed space and `f : E → F` a map
with values in a complete real normed space `F`. If `f` is `C¹` on an open convex set `s` and
`a, x ∈ s`, then `f x = f a + segmentAverageFDeriv f a x (x - a)`. -/
theorem Convex.eq_add_segmentAverageFDeriv_apply_sub (hs : Convex ℝ s) (hs' : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) (ha : a ∈ s) (hx : x ∈ s) :
    f x = f a + segmentAverageFDeriv f a x (x - a) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ f (a + t • (x - a))) [[(0 : ℝ), 1]] :=
    (hf.continuousOn_fderiv_of_isOpen hs' le_rfl).comp (by fun_prop)
      fun t ht ↦ segment_mem hs ha hx ht
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (a + t • (x - a))) MeasureTheory.volume
      0 1 := hcont.intervalIntegrable
  have hderiv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ f (a + t • (x - a)))
      (fderiv ℝ f (a + t • (x - a)) (x - a)) t := by
    intro t ht
    have hdiff : DifferentiableAt ℝ f (a + t • (x - a)) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hs'.mem_nhds (segment_mem hs ha hx ht))
    have hγ : HasDerivAt (fun t : ℝ ↦ a + t • (x - a)) (x - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - a)).const_add a
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hγ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.clm_apply continuousOn_const).intervalIntegrable
  rw [segmentAverageFDeriv, ContinuousLinearMap.intervalIntegral_apply hint, hFTC]
  simp

omit [CompleteSpace F] in
/-- Let `f : E → F` be a map between real normed spaces. If `f` is `Cⁿ⁺¹` on an open convex set
`s` containing `a` (for `n : ℕ∞`), then `x ↦ segmentAverageFDeriv f a x` is `Cⁿ` on `s`. -/
theorem ContDiffOn.segmentAverageFDeriv {n : ℕ∞} (hs : Convex ℝ s) (hs' : IsOpen s)
    (ha : a ∈ s) (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s) :
    ContDiffOn ℝ n (_root_.segmentAverageFDeriv f a) s := by
  have hf' : ContDiffOn ℝ n (fderiv ℝ f) s := hf.fderiv_of_isOpen hs' le_rfl
  refine ContDiffOn.parametric_intervalIntegral (f := fun x t ↦ fderiv ℝ f (a + t • (x - a)))
    hs' ?_
  refine hf'.comp (by fun_prop) fun y hy ↦ ?_
  exact segment_mem hs ha hy.1 hy.2

/-- **Hadamard's lemma**, coordinate-free form. Let `E` be a real normed space and `f : E → F` a
map with values in a complete real normed space `F`. If `f` is `Cⁿ⁺¹` on an open convex set `s`
containing `a` (for `n : ℕ∞`), there is a map `g : E → E →L[ℝ] F` which is `Cⁿ` on `s`, equals
`fderiv ℝ f a` at `a`, and satisfies `f x = f a + g x (x - a)` for all `x ∈ s`. -/
theorem Convex.exists_contDiffOn_eq_add_apply_sub {n : ℕ∞} (hs : Convex ℝ s) (hs' : IsOpen s)
    (ha : a ∈ s) (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s) :
    ∃ g : E → E →L[ℝ] F, ContDiffOn ℝ n g s ∧ g a = fderiv ℝ f a ∧
      ∀ x ∈ s, f x = f a + g x (x - a) :=
  ⟨segmentAverageFDeriv f a, hf.segmentAverageFDeriv hs hs' ha, segmentAverageFDeriv_self f a,
    fun _ hx ↦ hs.eq_add_segmentAverageFDeriv_apply_sub hs' (hf.of_le le_add_self) ha hx⟩

/-- **Hadamard's lemma**, basis form. Let `E` be a real normed space with a finite basis `b`, and
`f : E → F` a map with values in a complete real normed space `F`. If `f` is `Cⁿ⁺¹` on an open
convex set `s` containing `a` (for `n : ℕ∞`), there are maps `g i : E → F`, each `Cⁿ` on `s`,
with `g i a = fderiv ℝ f a (b i)` and `f x = f a + ∑ i, (b.repr (x - a) i) • g i x` for all
`x ∈ s`. -/
theorem Convex.exists_contDiffOn_eq_add_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) {n : ℕ∞} (hs : Convex ℝ s) (hs' : IsOpen s) (ha : a ∈ s)
    (hf : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s) :
    ∃ g : ι → E → F, (∀ i, ContDiffOn ℝ n (g i) s) ∧ (∀ i, g i a = fderiv ℝ f a (b i)) ∧
      ∀ x ∈ s, f x = f a + ∑ i, b.repr (x - a) i • g i x := by
  obtain ⟨G, hG, hGa, hfG⟩ := hs.exists_contDiffOn_eq_add_apply_sub hs' ha hf
  refine ⟨fun i x ↦ G x (b i), fun i ↦ hG.clm_apply contDiffOn_const,
    fun i ↦ by simp only [hGa], fun x hx ↦ ?_⟩
  conv_lhs => rw [hfG x hx, ← b.sum_repr (x - a)]
  simp [map_sum, map_smul]
