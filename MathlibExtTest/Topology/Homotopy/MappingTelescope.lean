/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.MappingTelescope

/-! # Tests of mapping telescope stages, seams and homotopy comparisons -/

open Topology MappingTelescope ContinuousMap
open scoped unitInterval NNReal
noncomputable section
namespace MathlibExtTest.MappingTelescope

private abbrev bonds : ∀ _ : ℕ, C(ℝ, ℝ) := fun n ↦ ⟨fun x ↦ 2 * x + n, by fun_prop⟩
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- In the 4,5 block, the odd strip has collapsed to the point 2*3+5 at paired stage 3,
-- but the even strip still retains its time and space coordinates.
example : pairEquiv (X := fun _ ↦ ℝ) bonds (strip bonds 5 (half, 3)) =
      stage (paired bonds) 3 11 ∧
    pairEquiv (X := fun _ ↦ ℝ) bonds (strip bonds 4 (half, 3)) =
      strip (paired bonds) 2 (half, 3) := by
  constructor
  · have h := pairEquiv_odd (X := fun _ ↦ ℝ) bonds 2 half 3
    convert h using 2; norm_num [bonds]
  · exact pairEquiv_even (X := fun _ ↦ ℝ) bonds 2 half 3

-- The identity telescope remembers the full ray, including a seam and a noninteger height.
example (b : Bool) : ((identityHomeomorph Bool (strip (ids Bool) 3 (half, b))).1 : ℝ) = 7 / 2 ∧
    identityHomeomorph Bool (strip (ids Bool) 3 (1, b)) = (4, b) := by
  obtain ⟨h, _⟩ := identityHomeomorph_strip Bool 3 half b
  obtain ⟨h', k⟩ := identityHomeomorph_strip Bool 3 1 b
  refine ⟨h.trans (by norm_num [half]), Prod.ext (Subtype.ext ?_) k⟩
  exact h'.trans (by norm_num)

private abbrev zeros : ∀ _ : ℕ, C(ℝ, ℝ) := fun _ ↦ .const _ 0
private def firstTest (n : ℕ) : C(I × ℝ, ℝ) := match n with
  | 0 => ⟨fun z ↦ (1 - (z.1 : ℝ)) * z.2, by fun_prop⟩
  | _ + 1 => .const _ 0

-- A collapse is not a homeomorphism in general. Actual distinct bottom points have
-- the same image under collapse, while the first seam really identifies their top ends.
example : stage (X := fun _ ↦ ℝ) zeros 0 2 ≠ stage zeros 0 5 ∧
    tailRet zeros (stage zeros 0 2) = tailRet zeros (stage zeros 0 5) ∧
    strip zeros 0 (1, 2) = strip zeros 0 (1, 5) := by
  have seam : ∀ n x, firstTest n (1, x) = firstTest (n + 1) (0, zeros n x) := by
    rintro (_ | n) x <;> simp [firstTest]
  refine ⟨fun h ↦ ?_, ?_, by rw [strip_one, strip_one]; rfl⟩
  · have e := congrArg (desc (X := fun _ ↦ ℝ) zeros firstTest seam) h
    simp only [desc_stage] at e; norm_num [firstTest] at e
  · rw [← strip_zero, ← strip_zero, tailRet_first, tailRet_first]; rfl

-- The identity and zero bonding maps are homotopic but not equal. The comparison and
-- its inverse preserve the actual stage coordinate rather than replacing it by zero.
private def shrink (_ : ℕ) : (ContinuousMap.id ℝ).Homotopy (.const ℝ 0) where
  toFun z := (1 - (z.1 : ℝ)) * z.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp

example : let e := changeEquiv (X := fun _ ↦ ℝ) zeros (g := ids ℝ) shrink
    e (stage zeros 2 9) = stage (ids ℝ) 2 9 ∧ e.symm (stage (ids ℝ) 3 7) = stage zeros 3 7 := by
  exact ⟨changeEquiv_stage zeros shrink 2 9, changeEquiv_symm_stage zeros shrink 3 7⟩

-- A genuinely non-strict domination: r after i translates the real coordinate by one.
-- The telescope is homotopy equivalent to two disjoint lines, not a contractible space.
private abbrev V := Bool × ℝ
private abbrev U := V × Bool
private def inc : C(V, U) := ⟨fun x ↦ ((x.1, x.2 + 1), false), by fun_prop⟩
private def ret : C(U, V) := ContinuousMap.fst
example : (ret.comp inc ≠ .id V) ∧
    Nonempty (HomotopyEquiv (MappingTelescope (X := fun _ ↦ U) (fun _ ↦ inc.comp ret)) V) := by
  constructor
  · intro e; have h := DFunLike.congr_fun e (false, 0); exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa [inc, ret] using congrArg Prod.snd h)
  · apply dominated_model U inc ret
    exact ⟨{ toFun z := (z.2.1, z.2.2 + (1 - (z.1 : ℝ)))
             continuous_toFun := by fun_prop
             map_zero_left := by intro x; simp [ret, inc]
             map_one_left := by intro x; simp }⟩

end MathlibExtTest.MappingTelescope
