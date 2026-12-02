/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A nonlinear comparison theorem for differential inequalities

Let `u` be a curve in a real normed space whose derivative satisfies `‖u'(t)‖ ≤ f (‖u t‖)` for
`t` in an interval containing `t₀`, where `f` is Lipschitz on `[0, ∞)`, and let `v ≥ 0` solve
the scalar equation `v' = f (v)` on `[0, ∞)` with `‖u t₀‖ ≤ v 0`. Then `‖u t‖ ≤ v (|t - t₀|)` for
all `t` in the interval, in both time directions. Mathlib's Grönwall inequality covers the case of
an affine `f`, `f x = K x + ε`.

The proof compares `‖u‖` with the barriers `v + δ e^{(K + 1)(t - a)}`, `δ > 0`, where `K` is
the Lipschitz constant of `f`: on such a barrier the derivative bound is strict, so Mathlib's
`image_norm_le_of_norm_deriv_right_lt_deriv_boundary'` applies, and letting `δ → 0` gives the
estimate. No inner product is needed, and only one-sided derivatives are used.

## Main results

* `norm_le_of_norm_deriv_right_le_comp_norm`: the forward estimate `‖u t‖ ≤ v t` on `[a, b]`,
  from right derivatives.
* `norm_le_comp_abs_sub_of_norm_deriv_le_comp_norm`: the two-sided estimate
  `‖u t‖ ≤ v (|t - t₀|)` on an interval `J ∋ t₀`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem D.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Nonlinear comparison, forward form.** Let `u : ℝ → E` be continuous on `[a, b]`, with
right derivative `u' t` at every `t ∈ [a, b)`, and let `f : ℝ → ℝ` be `K`-Lipschitz on
`[0, ∞)` with `‖u' t‖ ≤ f ‖u t‖` for `t ∈ [a, b)`. Let `v : ℝ → ℝ` be continuous on `[a, b]` and
nonnegative there, with right derivative `f (v t)` at every `t ∈ [a, b)`. If `‖u a‖ ≤ v a`, then
`‖u t‖ ≤ v t` for all `t ∈ [a, b]`. -/
theorem norm_le_of_norm_deriv_right_le_comp_norm {u u' : ℝ → E} {f v : ℝ → ℝ} {K : ℝ≥0}
    {a b : ℝ} (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hf : LipschitzOnWith K f (Ici 0)) (hineq : ∀ t ∈ Ico a b, ‖u' t‖ ≤ f ‖u t‖)
    (hv : ContinuousOn v (Icc a b)) (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (f (v t)) (Ici t) t)
    (hv0 : ∀ t ∈ Icc a b, 0 ≤ v t) (ha : ‖u a‖ ≤ v a) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ v t := by
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L : ℝ := (K : ℝ) + 1 with hL
  set δ : ℝ := ε / Real.exp (L * (b - a)) with hδ
  have hδpos : 0 < δ := by positivity
  set B : ℝ → ℝ := fun x ↦ v x + δ * Real.exp (L * (x - a)) with hB
  have hexp : ∀ x, HasDerivAt (fun x ↦ Real.exp (L * (x - a))) (Real.exp (L * (x - a)) * L) x :=
    fun x ↦ (((hasDerivAt_id x).sub_const a).const_mul L).exp.congr_deriv (by simp)
  have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (B := B)
    (B' := fun x ↦ f (v x) + δ * (Real.exp (L * (x - a)) * L)) hu hu'
    (by simpa [hB] using ha.trans (le_add_of_nonneg_right hδpos.le))
    (hv.add (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
    (fun x hx ↦ (hv' x hx).add ((hexp x).hasDerivWithinAt.const_mul δ))
    (fun x hx hux ↦ by
      have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx
      have hgap : ‖u x‖ - v x = δ * Real.exp (L * (x - a)) := by rw [hux]; ring
      have hlip : f ‖u x‖ - f (v x) ≤ K * (δ * Real.exp (L * (x - a))) := by
        have h := hf.dist_le_mul ‖u x‖ (norm_nonneg _) (v x) (hv0 x hxI)
        rw [Real.dist_eq, Real.dist_eq, hgap,
          abs_of_pos (by positivity : 0 < δ * Real.exp (L * (x - a)))] at h
        exact (le_abs_self _).trans h
      have hpos : 0 < δ * Real.exp (L * (x - a)) := by positivity
      calc ‖u' x‖ ≤ f ‖u x‖ := hineq x hx
        _ ≤ f (v x) + K * (δ * Real.exp (L * (x - a))) := by linarith
        _ < f (v x) + δ * (Real.exp (L * (x - a)) * L) := by
          have : δ * (Real.exp (L * (x - a)) * L) =
              K * (δ * Real.exp (L * (x - a))) + δ * Real.exp (L * (x - a)) := by
            rw [hL]; ring
          linarith) ht
  refine key.trans ?_
  have hle : Real.exp (L * (t - a)) ≤ Real.exp (L * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
  have : δ * Real.exp (L * (t - a)) ≤ ε := by
    calc δ * Real.exp (L * (t - a)) ≤ δ * Real.exp (L * (b - a)) :=
          mul_le_mul_of_nonneg_left hle hδpos.le
      _ = ε := by rw [hδ]; field_simp
  simp only [hB]
  linarith

/-- **Nonlinear comparison theorem.** Let `J ⊆ ℝ` be an interval (an order-connected set)
containing `t₀`, and let `u : ℝ → E` have derivative `u' t` within `J` at every `t ∈ J`. Let
`f : ℝ → ℝ` be `K`-Lipschitz on `[0, ∞)` with `‖u' t‖ ≤ f ‖u t‖` for `t ∈ J`. Let `v : ℝ → ℝ` be
nonnegative on `[0, ∞)`, with derivative `f (v t)` within `[0, ∞)` at every `t ≥ 0`. If
`‖u t₀‖ ≤ v 0`, then `‖u t‖ ≤ v (|t - t₀|)` for all `t ∈ J`. -/
theorem norm_le_comp_abs_sub_of_norm_deriv_le_comp_norm {J : Set ℝ} (hJ : J.OrdConnected)
    {u u' : ℝ → E} {f v : ℝ → ℝ} {K : ℝ≥0} {t₀ : ℝ} (hu : ∀ t ∈ J, HasDerivWithinAt u (u' t) J t)
    (hf : LipschitzOnWith K f (Ici 0)) (hineq : ∀ t ∈ J, ‖u' t‖ ≤ f ‖u t‖)
    (hv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (f (v t)) (Ici 0) t)
    (hv0 : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t) (ht₀ : t₀ ∈ J) (hvu : ‖u t₀‖ ≤ v 0) :
    ∀ t ∈ J, ‖u t‖ ≤ v |t - t₀| := by
  intro t ht
  have huc : ContinuousOn u J := fun x hx ↦ (hu x hx).continuousWithinAt
  have hvc : ∀ T, ContinuousOn v (Icc 0 T) := fun T x hx ↦
    ((hv x hx.1).continuousWithinAt).mono fun y hy ↦ hy.1
  have hv' : ∀ T, ∀ s ∈ Ico 0 T, HasDerivWithinAt v (f (v s)) (Ici s) s := fun T s hs ↦
    (hv s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  rcases le_total t₀ t with hle | hle
  · -- forward in time: compare `s ↦ u (t₀ + s)` with `v` on `[0, t - t₀]`
    have hmem : ∀ s ∈ Icc 0 (t - t₀), t₀ + s ∈ J := fun s hs ↦
      hJ.out ht₀ ht ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h := norm_le_of_norm_deriv_right_le_comp_norm (u := fun s ↦ u (t₀ + s))
      (u' := fun s ↦ u' (t₀ + s)) (a := 0) (b := t - t₀)
      (huc.comp (continuous_const.add continuous_id).continuousOn hmem)
      (fun s hs ↦ by
        have hJs : J ∈ 𝓝[≥] (t₀ + s) :=
          hJ.mem_nhdsGE (hmem s (Ico_subset_Icc_self hs)) ht (by linarith [hs.2])
        have h1 := ((hu _ (hmem s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hJs).scomp s
          ((hasDerivWithinAt_id s (Ici s)).const_add t₀)
          (fun x (hx : s ≤ x) ↦ show t₀ + s ≤ t₀ + x by linarith)
        simpa [Function.comp_def] using h1)
      hf (fun s hs ↦ hineq _ (hmem s (Ico_subset_Icc_self hs))) (hvc _) (hv' _)
      (fun s hs ↦ hv0 s hs.1) (by simpa using hvu) (t - t₀) ⟨by linarith, le_rfl⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ t - t₀)]
    simpa using h
  · -- backward in time: compare `s ↦ u (t₀ - s)` with `v` on `[0, t₀ - t]`
    have hmem : ∀ s ∈ Icc 0 (t₀ - t), t₀ - s ∈ J := fun s hs ↦
      hJ.out ht ht₀ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := norm_le_of_norm_deriv_right_le_comp_norm (u := fun s ↦ u (t₀ - s))
      (u' := fun s ↦ -u' (t₀ - s)) (a := 0) (b := t₀ - t)
      (huc.comp (continuous_const.sub continuous_id).continuousOn hmem)
      (fun s hs ↦ by
        have hJs : J ∈ 𝓝[≤] (t₀ - s) :=
          hJ.mem_nhdsLE ht (hmem s (Ico_subset_Icc_self hs)) (by linarith [hs.2])
        have h1 := ((hu _ (hmem s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin hJs).scomp s
          ((hasDerivWithinAt_id s (Ici s)).const_sub t₀)
          (fun x (hx : s ≤ x) ↦ show t₀ - x ≤ t₀ - s by linarith)
        simpa [Function.comp_def] using h1)
      hf (fun s hs ↦ by simpa using hineq _ (hmem s (Ico_subset_Icc_self hs))) (hvc _) (hv' _)
      (fun s hs ↦ hv0 s hs.1) (by simpa using hvu) (t₀ - t) ⟨by linarith, le_rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t₀ - t)]
    simpa using h
