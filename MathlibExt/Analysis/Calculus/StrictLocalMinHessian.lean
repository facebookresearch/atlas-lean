/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import MathlibExt.Topology.Order.LocalExtr

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Calculus.AffinePotentialMinimum

/-!
# Second-order sufficient condition for a strict local minimum

For a real-valued function on $\mathbb{R}^n$ that is $C^2$ near $x$, a zero first derivative and a
positive definite second derivative at $x$ imply a strict local minimum. Compactness of the unit
sphere gives a uniform positive lower bound for the Hessian quadratic form at $x$. Continuity
preserves half that bound nearby, and `affine_potential_minimum_bound` applies along each segment.

## References

* D. P. Bertsekas, *Nonlinear Programming*, MIT 6.252, Spring 2003, Lecture 2, “Sufficient
  conditions for a local min” (PDF p. 5),
  <https://ocw.mit.edu/courses/6-252j-nonlinear-programming-spring-2003/6252_slides02.pdf>.
  The slides use a Taylor expansion at the critical point; here the proof uses Taylor's theorem
  along the segment and includes the vacuous zero-dimensional case.
-/

open Filter Metric Set
open scoped Topology

public section

namespace MetaMathlibExt

/-- **Second-order sufficient condition for a strict local minimum.** Let
$f : \mathbb{R}^n \to \mathbb{R}$ be twice continuously differentiable on a neighborhood of $x$.
Suppose the first Fréchet derivative $Df(x)$ is zero and the Hessian quadratic form
$D(Df)(x)(v)(v)$ is positive for every nonzero $v$. Then $f(x) < f(y)$ for all $y \ne x$ in some
neighborhood of $x$. This includes $n = 0$, for which there are no distinct nearby points.

Source: D. P. Bertsekas, *Nonlinear Programming*, MIT 6.252, Spring 2003, Lecture 2,
“Sufficient conditions for a local min” (PDF p. 5). -/
theorem isStrictLocalMin_of_posDef_secondFDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ 2 f x) (hstat : fderiv ℝ f x = 0)
    (hpos : ∀ v ≠ 0, 0 < fderiv ℝ (fderiv ℝ f) x v v) : IsStrictLocalMin f x := by
  let H := fderiv ℝ (fderiv ℝ f)
  have hq : Continuous (fun u => H x u u) := ((H x).continuous).clm_apply continuous_id
  obtain ⟨α, hα, hmin⟩ : ∃ α > 0, ∀ u ∈ sphere (0 : Fin n → ℝ) 1, α ≤ H x u u := by
    by_cases hs : (sphere (0 : Fin n → ℝ) 1).Nonempty
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hs hq.continuousOn
      have hu₀ : u ≠ 0 := by
        intro heq
        simp [heq] at hu
      exact ⟨H x u u, hpos u hu₀, hmin⟩
    · exact ⟨1, zero_lt_one, fun u hu => (hs ⟨u, hu⟩).elim⟩
  have hHcont : ContinuousAt H x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 x, ∀ u ∈ sphere (0 : Fin n → ℝ) 1, α / 2 < H z u u := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hcont : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => H p.1 p.2 p.2) (x, u) :=
      ((hHcont.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact continuousAt_const.eventually_lt hcont ((half_lt_self hα).trans_le (hmin u hu))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp ((hf.eventually (by simp)).and hnear)
  change ∀ᶠ y in 𝓝[≠] x, f x < f y
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds x hr),
    self_mem_nhdsWithin] with y hy hyx
  let v := y - x
  have hv₀ : v ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hyx)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      inv_mul_cancel₀ hv.ne']
  have hvu : v = ‖v‖ • u := (smul_inv_smul₀ hv.ne' v).symm
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (by
      simpa only [mem_ball, dist_eq_norm, v] using hy)
  have hH (t : ℝ) (ht : t ∈ Icc 0 1) : α / 2 * ‖v‖ ^ 2 ≤ H (x + t • v) v v := calc
    _ ≤ H (x + t • v) u u * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hball (hseg t ht)).2 u hu).le (sq_nonneg _)
    _ = H (x + t • v) (‖v‖ • u) (‖v‖ • u) := by
      simp
      ring
    _ = H (x + t • v) v v := congrArg₂ (fun a b => H (x + t • v) a b) hvu.symm hvu.symm
  have hbound := affine_potential_minimum_bound (α := α / 2) (h := v) (x0 := x)
    ⊤ Submodule.mem_top (fun w _ => by rw [hstat, zero_apply])
    (fun t ht => (hball (hseg t ht)).1) hH
  have hxv : x + v = y := by rw [add_comm, show v = y - x from rfl, sub_add_cancel]
  rw [hxv] at hbound
  exact sub_pos.mp ((show 0 < α / 2 * ‖v‖ ^ 2 / 2 by positivity).trans_le hbound)

end MetaMathlibExt
