/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.MarkedConfiguration
import Mathlib.Tactic

noncomputable section

open MarkedConfiguration Set Function FundamentalGroup
open scoped unitInterval

namespace MarkedConfigurationTest

private abbrev nval (i : Fin 3) : ℝ := i.val
private def row : Ordered 3 := ⟨fun i ↦ (nval i : ℂ), fun _ _ h ↦
  Fin.ext (Nat.cast_injective (R := ℝ) (Complex.ofReal_injective h))⟩
private abbrev rot : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

-- All three points move on actual tracks. In the interior the imaginary coordinates
-- distinguish the starting slots; at the endpoints the real coordinates distinguish them.
private def track (t : I) (i : Fin 3) : ℂ :=
  ⟨(1 - t.val) * nval i + t.val * nval (rot i), t.val * (1 - t.val) * nval i⟩
private lemma separate (t : I) : Injective (track t) := by
  intro i j h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (1 - t.val) * nval i + t.val * nval (rot i) =
    (1 - t.val) * nval j + t.val * nval (rot j) at hr
  change t.val * (1 - t.val) * nval i = t.val * (1 - t.val) * nval j at hi
  by_cases hz : t.val = 0
  · apply Fin.ext; apply Nat.cast_injective (R := ℝ); simpa [hz] using hr
  by_cases ho : t.val = 1
  · apply rot.injective; apply Fin.ext; apply Nat.cast_injective (R := ℝ); simpa [ho] using hr
  apply Fin.ext; apply Nat.cast_injective (R := ℝ)
  exact mul_left_cancel₀ (mul_ne_zero hz (sub_ne_zero.mpr (Ne.symm ho))) hi
private def motion : Path row (rot⁻¹ • row) where
  toFun t := ⟨track t, separate t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    simp only [track, Complex.mk_eq_add_mul_I]; fun_prop
  source' := by apply Subtype.ext; funext i; apply Complex.ext <;> simp [track, row]
  target' := by
    apply Subtype.ext; funext i; change track 1 i = (nval (rot i) : ℂ)
    apply Complex.ext <;> simp [track]
private abbrev b := forgetOrder row
private lemma sameBase : forgetOrder (rot⁻¹ • row) = b :=
  MulAction.orbitRel.Quotient.quotient_smul_eq (g := rot⁻¹)
private def loop : Path b b := (motion.map (orderedCover 3).continuous).cast rfl sameBase.symm

-- The cyclic loop takes the mark at the real point 0 to the real point 1, not 2.
private lemma transported (i : Fin 3) :
    (covering 3).monodromy (.mk loop) (labels row i) = labels row (rot i) := by
  let l : C(I, Marked 3) := ⟨fun t ↦ marked (motion t) i, by
    apply Continuous.subtype_mk
    exact ((orderedCover 3).continuous.comp motion.continuous).prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp motion.continuous))⟩
  apply Subtype.ext
  have h := (covering 3).monodromy_eq_apply_one (γ := loop) (e := labels row i) (Γ := l) rfl
    (show l 0 = (labels row i).val by rw [labels_apply]; exact congrArg (marked · i) motion.source)
  refine h.trans ((congrArg (marked · i) motion.target).trans ?_)
  rw [labels_apply]; exact Subtype.ext (Prod.ext sameBase rfl)
example : ((covering 3).monodromy (.mk loop) (labels row 0)).val.val.2 = (1 : ℂ) := by
  rw [transported, labels_apply, show rot 0 = 1 by decide]
  change ((nval (1 : Fin 3) : ℝ) : ℂ) = 1; norm_num [nval]
example : (labels row).symm ((covering 3).monodromy (.mk loop) (labels row 2)) = 0 := by
  rw [transported, Equiv.symm_apply_apply]; decide

-- This same three-fold cover is connected, has trivial deck group and is not regular:
-- a deck map cannot exchange the two marks even though a loop does move them.
example : PathConnectedSpace (Marked 3) ∧ (∀ x : Base 3, Nat.card (forget ⁻¹' {x}) = 3) ∧
    Subsingleton (deck (@forget 3)) ∧ ¬ IsQuotientCoveringMap (@forget 3) (deck (@forget 3)) := by
  refine ⟨marked_pathConnected (by decide), card_fiber, ⟨fun d e ↦
    (deck_eq_one (by decide) d).trans (deck_eq_one (by decide) e).symm⟩, ?_⟩
  intro h
  obtain ⟨d, hd⟩ := h.apply_eq_iff_mem_orbit.mp
    (show forget (marked row 1) = forget (marked row 0) from rfl)
  change d • marked row 0 = marked row 1 at hd
  rw [deck_eq_one (by decide) d, one_smul] at hd
  have bad : (0 : Fin 3) = 1 := row.property (congrArg (fun a : Marked 3 ↦ a.val.2) hd)
  exact (by decide : (0 : Fin 3) ≠ 1) bad

private def pair : Ordered 2 := ⟨fun i ↦ if i = 0 then Complex.I else -Complex.I, by
  intro i j h; have hi := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num at hi⟩
example : (swapDeck • marked pair 0).val.2 = -Complex.I := by rw [swap_at]; rfl
example : (swapDeck • (swapDeck • marked pair 1)) = marked pair 1 := by
  rw [swap_at, swap_at, Equiv.swap_apply_self]
example (d : deck (@forget 2)) (h : d ≠ 1) : d = swapDeck := (deck_two d).resolve_left h

-- Empty configurations have no mark; the zero-sheet statement is not an existence claim.
example (x : Base 0) : IsEmpty (forget ⁻¹' {x}) := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  exact ⟨fun y ↦ Fin.elim0 ((labels z).symm y)⟩

end MarkedConfigurationTest
