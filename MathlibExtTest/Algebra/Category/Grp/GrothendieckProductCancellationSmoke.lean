/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroupConcrete
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic.NormNum

/-!
# Product completion and concrete cancellation consumers

Natural numbers retain distinct canonical classes. In the noncancellative
monoid WithTop ℕ, the absorbing top element has the same class as zero.
Product completion keeps the nonzero natural-number component while the
absorbing component vanishes, and its actual inverse recovers the original class.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace GrothendieckProductCancellationConsumer

private abbrev G (M : Type*) [AddCommMonoid M] := Algebra.GrothendieckAddGroup M
private abbrev ofNat := (Algebra.GrothendieckAddGroup.of : ℕ →+ G ℕ)
private abbrev ofTop := (Algebra.GrothendieckAddGroup.of : WithTop ℕ →+ G (WithTop ℕ))

private theorem naturals_injective : Function.Injective ofNat :=
  (Algebra.GrothendieckAddGroup.of_injective_iff_isCancelAdd (M := ℕ)).mpr inferInstance

private theorem absorbing_zero : ofTop ⊤ = 0 := by
  have h : ofTop ⊤ = ofTop 0 :=
    (Algebra.GrothendieckAddGroup.of_eq_of_iff (⊤ : WithTop ℕ) 0).mpr ⟨⊤, by simp⟩
  exact h.trans (_root_.map_zero ofTop)

example : ofNat 1 ≠ ofNat 2 := by
  intro h
  have hn := naturals_injective h
  norm_num at hn

example : ofTop ⊤ = ofTop 0 ∧ ¬ Function.Injective ofTop ∧ ¬ IsCancelAdd (WithTop ℕ) := by
  have he : ofTop ⊤ = ofTop 0 := absorbing_zero.trans (_root_.map_zero ofTop).symm
  have hn : ¬ Function.Injective ofTop := by
    intro h
    have hz := h he
    simp at hz
  refine ⟨he, hn, ?_⟩
  intro hc
  exact hn ((Algebra.GrothendieckAddGroup.of_injective_iff_isCancelAdd
    (M := WithTop ℕ)).mpr hc)

private def mixed : G (ℕ × WithTop ℕ) := Algebra.GrothendieckAddGroup.of (3, ⊤)
private abbrev productEquiv :=
  Algebra.GrothendieckAddGroup.prodEquiv (M := ℕ) (N := WithTop ℕ)

private theorem mixed_image : productEquiv mixed = (ofNat 3, 0) := by
  have h := Algebra.GrothendieckAddGroup.prodEquiv_of (3 : ℕ) (⊤ : WithTop ℕ)
  rw [absorbing_zero] at h
  exact h

example : productEquiv mixed = (ofNat 3, 0) ∧ mixed ≠ 0 := by
  refine ⟨mixed_image, ?_⟩
  intro hzero
  have h := congrArg (fun x : G (ℕ × WithTop ℕ) => (productEquiv x).1) hzero
  rw [mixed_image, _root_.map_zero] at h
  change ofNat 3 = 0 at h
  have hz : ofNat 3 = ofNat 0 := h.trans (_root_.map_zero ofNat).symm
  have hn := naturals_injective hz
  norm_num at hn

example : productEquiv.symm (ofNat 3, 0) = mixed := by
  have h := productEquiv.symm_apply_apply mixed
  rw [mixed_image] at h
  exact h

end GrothendieckProductCancellationConsumer
