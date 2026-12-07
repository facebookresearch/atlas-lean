/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# Pasting three comparison equations in any category

Ordinary Iso cancellation retains every supplied comparison and structural
isomorphism. The generic theorem applies in any category.
-/

@[expose] public section

namespace CategoryTheory.Iso

open Category

universe v u

/-- Compose three comparison equations with their original structural Isos. -/
theorem threeComparisons_comp {D : Type u} [Category.{v} D]
    {x y z y' w w' z' z'' m n : D}
    (B : x ≅ y) (A : x ≅ z) (S : y ≅ y') (T : z ≅ z')
    (O : x ≅ m) (P : m ≅ y') (Q : m ≅ w)
    (O' : x ≅ n) (P' : n ≅ w') (Q' : n ≅ z'')
    (alpha : w ≅ w') (beta : z' ≅ z'')
    (hB : B ≪≫ S = O ≪≫ P)
    (hM : O ≪≫ Q = O' ≪≫ P' ≪≫ alpha.symm)
    (hA : A ≪≫ T = O' ≪≫ Q' ≪≫ beta.symm) :
    B.symm ≪≫ A =
      S ≪≫ P.symm ≪≫ Q ≪≫ alpha ≪≫ P'.symm ≪≫ Q' ≪≫ beta.symm ≪≫ T.symm := by
  have hO : O.symm ≪≫ O' = Q ≪≫ alpha ≪≫ P'.symm := by
    have h := congrArg (fun I => O.symm ≪≫ I ≪≫ alpha ≪≫ P'.symm) hM
    simpa [Iso.trans_assoc] using h.symm
  calc
    B.symm ≪≫ A = S ≪≫ (B ≪≫ S).symm ≪≫ (A ≪≫ T) ≪≫ T.symm := by
      simp [Iso.trans_assoc]
    _ = S ≪≫ (O ≪≫ P).symm ≪≫ (O' ≪≫ Q' ≪≫ beta.symm) ≪≫ T.symm := by
      rw [hB, hA]
    _ = S ≪≫ P.symm ≪≫ (O.symm ≪≫ O') ≪≫ Q' ≪≫ beta.symm ≪≫ T.symm := by
      simp [Iso.trans_assoc]
    _ = S ≪≫ P.symm ≪≫ Q ≪≫ alpha ≪≫ P'.symm ≪≫ Q' ≪≫ beta.symm ≪≫ T.symm := by
      rw [hO]
      simp [Iso.trans_assoc]

end CategoryTheory.Iso

#print axioms CategoryTheory.Iso.threeComparisons_comp
