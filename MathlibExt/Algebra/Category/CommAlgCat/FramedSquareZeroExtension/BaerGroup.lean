/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerAssociativity

/-!
# Baer addition on framed commutative square-zero extension classes

Isomorphism classes of square-zero k-algebra extensions of S with fixed kernel framing in M
form an abelian group. Addition is the fiber product over S modulo the anti-diagonal kernel.
The split extension represents zero, and negation changes the kernel framing by additive inverse.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-! ### The Baer abelian group on extension classes -/

/-- Framed commutative square-zero extension classes form an abelian group
under binary Baer addition. Its zero is the split extension and its inverse
negates the fixed kernel framing. -/
noncomputable instance instAddCommGroupExalcomm (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) :
    AddCommGroup (_root_.Quotient (FramedSquareZeroExtension.setoid S M)) := by
  letI : Add (_root_.Quotient (FramedSquareZeroExtension.setoid S M)) :=
    ⟨exalcommAdd S M⟩
  letI : Zero (_root_.Quotient (FramedSquareZeroExtension.setoid S M)) :=
    ⟨Quotient.mk' (FramedSquareZeroExtension.split S M)⟩
  letI : Neg (_root_.Quotient (FramedSquareZeroExtension.setoid S M)) :=
    ⟨exalcommNeg S M⟩
  letI : Sub (_root_.Quotient (FramedSquareZeroExtension.setoid S M)) :=
    ⟨fun x y => exalcommAdd S M x (exalcommNeg S M y)⟩
  exact
    { add := exalcommAdd S M
      add_assoc := exalcommAdd_assoc S M
      zero := Quotient.mk' (FramedSquareZeroExtension.split S M)
      zero_add := exalcommAdd_split_left S M
      add_zero := exalcommAdd_split_right S M
      neg := exalcommNeg S M
      neg_add_cancel := exalcommAdd_neg_left S M
      add_comm := exalcommAdd_comm S M
      sub := fun x y => exalcommAdd S M x (exalcommNeg S M y)
      sub_eq_add_neg := fun _ _ => rfl
      nsmul := nsmulRec
      zsmul := zsmulRec }

/-- Addition of quotient representatives is represented by the explicit
binary fiber quotient. -/
@[simp]
theorem exalcomm_mk_add_mk (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e₁ e₂ : FramedSquareZeroExtension S M) :
    (Quotient.mk' e₁ + Quotient.mk' e₂ : Exalcomm S M) =
      Quotient.mk' (e₁.baerSumRep e₂) :=
  rfl

/-- The zero extension class is represented by the canonical split
extension. -/
@[simp]
theorem exalcomm_zero_eq (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) :
    (0 : Exalcomm S M) = Quotient.mk' (FramedSquareZeroExtension.split S M) :=
  rfl

/-- Negation of a quotient representative negates its fixed kernel
framing. -/
@[simp]
theorem exalcomm_neg_mk (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e : FramedSquareZeroExtension S M) :
    -(Quotient.mk' e : Exalcomm S M) = Quotient.mk' e.neg :=
  rfl

end CommAlgCat
