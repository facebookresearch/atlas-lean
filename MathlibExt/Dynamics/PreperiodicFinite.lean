/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Northcott
public import MathlibExt.Dynamics.Preperiodic

/-!
# Finiteness of preperiodic points under height growth
-/

public section

namespace Function

/-- If a real-valued height satisfies the Northcott property and
`b * h x - c₀ ≤ h (f x)` for all `x`, with `1 < b`, then `f` has finitely many preperiodic points.

The proof is adapted from the repository's formalization of B.-H. Im and M. Larsen,
*Open conditions for infinite multiplicity eigenvalues on elliptic curves* (2005), arXiv:math/0503156v1. -/
theorem finite_set_isPreperiodicPt_of_descent {α : Type*} {f : α → α} {h : α → ℝ}
    {b c₀ : ℝ} (hb : 1 < b) (H : ∀ x, b * h x - c₀ ≤ h (f x)) [Northcott h] :
    {x | IsPreperiodicPt f x}.Finite := by
  refine (Northcott.finite_le (h := h) (c₀ / (b - 1))).subset fun x hx ↦ ?_
  have hx' : (forwardOrbit f x).Finite := hx
  have hxx := mem_forwardOrbit_self f x
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image _ h hx' ⟨x, hxx⟩
  have hfy : f y ∈ forwardOrbit f x := by
    obtain ⟨n, rfl⟩ := mem_forwardOrbit.mp hy
    exact mem_forwardOrbit.mpr ⟨n + 1, iterate_succ_apply' f n x⟩
  refine (hmax x hxx).trans ((le_div_iff₀' (sub_pos.mpr hb)).mpr ?_)
  rw [sub_mul, one_mul]
  exact sub_le_comm.mp ((H y).trans (hmax (f y) hfy))

end Function
