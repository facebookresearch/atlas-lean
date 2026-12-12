/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FixedPoint.StrictlySubhomogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Filter
open scoped Topology

private noncomputable def stock (x : Unit → ℝ) (_ : Unit) : ℝ := 2 * x () / (1 + x ())

example : ∃! x : Unit → ℝ, (∀ i, 0 < x i) ∧ stock x = x := by
  apply (StrictlySubhomogeneous.exists_pos_fixed_iff stock ?_ ?_ ?_ (fun _ => 1)
    (by simp) 2 ?_).2.mpr (by norm_num)
  · intro x hx y hy hxy i
    have hx' : 0 ≤ x () := hx (); have hy' : 0 ≤ y () := hy ()
    unfold stock
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [hxy ()]
  · refine ⟨fun _ => 2, fun x hx i => ?_⟩
    have hx' : 0 ≤ x () := hx ()
    exact (div_le_iff₀ (by linarith : 0 < 1 + x ())).mpr (by linarith)
  · intro x hx i s hs t ht hst
    have hx' := hx (); change 0 < s at hs; change 0 < t at ht
    change 2 * (t * x ()) / (1 + t * x ()) / t < 2 * (s * x ()) / (1 + s * x ()) / s
    field_simp [show 0 < 1 + t * x () by positivity, show 0 < 1 + s * x () by positivity]
    nlinarith [mul_pos (sub_pos.mpr hst) hx', sq_pos_of_pos hx', mul_pos ht hs]
  · intro i
    apply Tendsto.congr' (f₁ := fun t : ℝ => 2 / (1 + t))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 2 / (1 + t) = 2 * (t * 1) / (1 + t * 1) / t
      rw [mul_one]; field_simp [(show 0 < t from ht).ne']
    · have H : ContinuousAt (fun t : ℝ => 2 / (1 + t)) 0 := by fun_prop (disch := norm_num)
      have hlim : Tendsto (fun t : ℝ => 2 / (1 + t)) (𝓝[>] 0) (𝓝 (2 / (1 + (0 : ℝ)))) :=
        H.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [add_zero, div_one, mul_one] using hlim
