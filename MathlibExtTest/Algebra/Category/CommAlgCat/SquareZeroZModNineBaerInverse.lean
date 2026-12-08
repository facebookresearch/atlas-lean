/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Constructor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Nontriviality
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# The Baer inverse of the framed extension ℤ/9 → ℤ/3

The kernel consists of zero, three and six. Dividing the natural representative
by three frames its element three by one. Negating the framing changes this
value to two. Every unital ring map from ℤ/9 to itself fixes three, so these
two framings are inequivalent. Their Baer classes are distinct, and the
original class is nonzero by the natural-cast obstruction at three.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat

namespace MathlibExtTest.SquareZeroZModNineBaerInverse

private abbrev S : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 3)
private abbrev E : CommAlgCat ℤ := CommAlgCat.of ℤ (ZMod 9)
private abbrev M : ModuleCat (ZMod 3) := ModuleCat.of (ZMod 3) (ZMod 3)

private def residue : E ⟶ S := CommAlgCat.ofHom
  { toRingHom := ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)
    commutes' := by
      intro z
      change (ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)) (z : ZMod 9) = (z : ZMod 3)
      exact map_intCast _ _ }

private abbrev kernel : Ideal (ZMod 9) := RingHom.ker residue.hom.toRingHom

private theorem residue_surjective : Function.Surjective residue.hom := by
  intro a
  fin_cases a
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

private theorem residue_zero_cases (x : ZMod 9) (hx : residue.hom x = 0) :
    x = 0 ∨ x = 3 ∨ x = 6 := by
  fin_cases x <;> norm_num at hx ⊢

private def kernelFrame : ↥kernel ≃+ ZMod 3 where
  toFun x := (x.val.val / 3 : ℕ)
  invFun a := ⟨(3 : ZMod 9) * (a.val : ZMod 9), by
    change residue.hom ((3 : ZMod 9) * (a.val : ZMod 9)) = 0
    rw [map_mul]
    norm_num⟩
  left_inv x := by
    apply Subtype.ext
    change (3 : ZMod 9) * (((x.val.val / 3 : ℕ) : ZMod 3).val : ZMod 9) = x.val
    rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with hx | hx | hx <;>
      norm_num [hx]
  right_inv a := by
    change ((((3 : ZMod 9) * (a.val : ZMod 9)).val / 3 : ℕ) : ZMod 3) = a
    fin_cases a <;> norm_num
  map_add' x y := by
    change (((x.val + y.val).val / 3 : ℕ) : ZMod 3) =
      ((x.val.val / 3 : ℕ) : ZMod 3) + ((y.val.val / 3 : ℕ) : ZMod 3)
    rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with hx | hx | hx <;>
      rcases residue_zero_cases y.val (RingHom.mem_ker.mp y.property) with hy | hy | hy <;>
        norm_num [hx, hy]

private theorem kernel_square_zero : kernel * kernel = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change x * y = 0
  rcases residue_zero_cases x (RingHom.mem_ker.mp hx) with hx' | hx' | hx' <;>
    rcases residue_zero_cases y (RingHom.mem_ker.mp hy) with hy' | hy' | hy' <;>
      norm_num [hx', hy']

private theorem kernelFrame_mul (a : ZMod 9) (x : ↥kernel) (hx : a * x.val ∈ kernel) :
    kernelFrame ⟨a * x.val, hx⟩ = residue.hom a * kernelFrame x := by
  change (((a * x.val).val / 3 : ℕ) : ZMod 3) =
    residue.hom a * ((x.val.val / 3 : ℕ) : ZMod 3)
  rcases residue_zero_cases x.val (RingHom.mem_ker.mp x.property) with h0 | h3 | h6
  · simp [h0]
  · rw [h3]
    fin_cases a <;> norm_num
  · rw [h6]
    fin_cases a <;> norm_num

/-- The nonsplit extension with its finite-coordinate additive kernel framing. -/
private def extension : FramedSquareZeroExtension S M :=
  FramedSquareZeroExtension.ofAdditiveFraming residue residue_surjective kernel_square_zero
    kernelFrame (by
      intro a x
      change kernelFrame (a • x : ↥kernel) = residue.hom a * kernelFrame x
      exact kernelFrame_mul a x (a • x).property)

private def three : ↥extension.ker :=
  ⟨(3 : ZMod 9), by change residue.hom 3 = 0; decide⟩

/-- The actual kernel element three has frame one. -/
theorem frame_three : extension.kerIso three = (1 : ZMod 3) := by
  rw [extension, FramedSquareZeroExtension.ofAdditiveFraming_kerIso_apply]
  change (((3 : ZMod 9).val / 3 : ℕ) : ZMod 3) = 1
  norm_num

/-- Negating the framing sends the same kernel element to two. -/
theorem neg_frame_three : extension.neg.kerIso three = (2 : ZMod 3) := by
  rw [FramedSquareZeroExtension.neg_kerIso, frame_three]
  decide

/-- The negated framing is distinguished from the original frame at three. -/
theorem neg_frame_three_ne_one : extension.neg.kerIso three ≠ (1 : ZMod 3) := by
  rw [neg_frame_three]
  decide

/-- A unital algebra isomorphism cannot identify these two fixed framings. -/
theorem no_neg_framed_equiv : ¬ extension.neg.Equiv extension := by
  rintro ⟨φ, _, hframe⟩
  have hfix : φ.hom three.val = three.val := by
    change φ.hom (3 : ZMod 9) = (3 : ZMod 9)
    exact map_natCast φ.hom.hom 3
  have hy : φ.hom three.val ∈ extension.ker := by
    rw [hfix]
    exact three.property
  have h := hframe three hy
  have hsub : (⟨φ.hom three.val, hy⟩ : ↥extension.ker) = three := Subtype.ext hfix
  rw [hsub, frame_three, neg_frame_three] at h
  exact (by decide : (1 : ZMod 3) ≠ 2) h

private def nonsplitClass : Exalcomm S M := Quotient.mk' extension

/-- The actual Baer inverse differs from the original extension class. -/
theorem baer_inverse_ne_self : -nonsplitClass ≠ nonsplitClass := by
  intro h
  have h' : (Quotient.mk' extension.neg : Exalcomm S M) = Quotient.mk' extension := by
    simpa only [nonsplitClass, exalcomm_neg_mk] using h
  exact no_neg_framed_equiv (Quotient.exact h')

/-- Three vanishes in the base algebra and survives in the extending algebra. -/
theorem nonsplitClass_ne_zero : nonsplitClass ≠ 0 := by
  change (Quotient.mk' extension : Exalcomm S M) ≠ 0
  exact exalcomm_mk_ne_zero_of_natCast S M extension 3 (by decide) (by
    change (3 : ZMod 9) ≠ 0
    decide)

end MathlibExtTest.SquareZeroZModNineBaerInverse
