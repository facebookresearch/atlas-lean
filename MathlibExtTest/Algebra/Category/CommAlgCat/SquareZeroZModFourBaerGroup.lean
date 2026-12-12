/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.CommAlgCat.SquareZeroZModFour
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerGroup
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Nontriviality
public meta import Mathlib.Tactic.NormNum

/-!
# A nonzero Baer class of order two

The framed extension ℤ/4 → ℤ/2 has no algebra section and is not equivalent
to the split extension. Its fixed ℤ/2 framing is unchanged by negation.
Its actual Baer class is therefore nonzero and equal to its own inverse.
Adding this class to itself gives zero, and the binary Baer representative
is framed equivalent to the split extension.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CommAlgCat

namespace MathlibExtTest.SquareZeroZModFourBaerGroup

open SquareZeroZModFour

def nonsplitClass : Exalcomm S M := Quotient.mk' extension

theorem nonsplitClass_ne_zero : nonsplitClass ≠ 0 := by
  change (Quotient.mk' extension : Exalcomm S M) ≠ 0
  exact exalcomm_mk_ne_zero_of_natCast S M extension 2
    (by
      change (2 : ZMod 2) = 0
      exact ZMod.natCast_self 2)
    (by
      change (2 : ZMod 4) ≠ 0
      exact two_nonzero)

theorem negative_class_eq_self : -nonsplitClass = nonsplitClass := by
  change -(Quotient.mk' extension : Exalcomm S M) = Quotient.mk' extension
  rw [exalcomm_neg_mk S M extension]
  exact Quotient.sound negative_framing_equiv_self

theorem nonsplitClass_add_self : nonsplitClass + nonsplitClass = 0 := by
  calc
    _ = nonsplitClass + (-nonsplitClass) :=
      congrArg (fun x => nonsplitClass + x) negative_class_eq_self.symm
    _ = 0 := add_neg_cancel nonsplitClass

theorem nonzero_two_torsion : nonsplitClass ≠ 0 ∧ nonsplitClass + nonsplitClass = 0 :=
  ⟨nonsplitClass_ne_zero, nonsplitClass_add_self⟩

theorem actual_baer_sum_equiv_split :
    (extension.baerSumRep extension).Equiv (FramedSquareZeroExtension.split S M) := by
  exact @Quotient.exact (FramedSquareZeroExtension S M)
    (FramedSquareZeroExtension.setoid S M)
    (extension.baerSumRep extension) (FramedSquareZeroExtension.split S M) (by
      change (Quotient.mk' (extension.baerSumRep extension) : Exalcomm S M) =
        Quotient.mk' (FramedSquareZeroExtension.split S M)
      rw [← exalcomm_mk_add_mk S M extension extension, ← exalcomm_zero_eq S M]
      exact nonsplitClass_add_self)

end MathlibExtTest.SquareZeroZModFourBaerGroup
