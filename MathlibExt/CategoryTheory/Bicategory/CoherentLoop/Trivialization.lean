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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Composition
public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Cancellation

/-!
# Trivializations of coherent signed loop words

A specified trivialization of each letter extends to every word through the
original right unitor. This extension is compatible with the constructed word
concatenation comparison, so its multiplication equation is an output proof.
For an adjoint equivalence, the inverse letter uses the trivialization already
proved compatible with both of its original caps.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory IdentityLoop.UnitNormalization

universe w v u l

variable {B : Type u} [Bicategory.{w, v} B] {a : B} {L : Type l}
  {f : L → (a ⟶ a)}

/-- Extend letter trivializations using the original composition pasting. -/
def wordTrivialization (T : (x : L) → f x ≅ 𝟙 a) :
    (xs : List L) → wordValue f xs ≅ 𝟙 a
  | [] => Iso.refl (𝟙 a)
  | x :: xs => compositeTrivialization (T x) (wordTrivialization T xs)

/-- The whole word trivialization preserves the actual concatenation comparison. -/
theorem wordTrivialization_composition (T : (x : L) → f x ≅ 𝟙 a)
    (xs ys : List L) :
    wordComposition f xs ys ≪≫ wordTrivialization T (xs ++ ys) =
      compositeTrivialization (wordTrivialization T xs) (wordTrivialization T ys) := by
  induction xs with
  | nil =>
    rw [wordComposition_left_unit]
    exact (compositeTrivialization_left_unit (wordTrivialization T ys)).symm
  | cons x xs ih =>
    calc
      _ = α_ (f x) (wordValue f xs) (wordValue f ys) ≪≫
          compositeTrivialization (T x)
            (wordComposition f xs ys ≪≫ wordTrivialization T (xs ++ ys)) := by
        rw [wordComposition_cons]
        change ((α_ (f x) (wordValue f xs) (wordValue f ys) ≪≫
            whiskerLeftIso (f x) (wordComposition f xs ys)) ≪≫
          compositeTrivialization (T x) (wordTrivialization T (xs ++ ys))) =
            α_ (f x) (wordValue f xs) (wordValue f ys) ≪≫
              compositeTrivialization (T x)
                (wordComposition f xs ys ≪≫ wordTrivialization T (xs ++ ys))
        rw [Iso.trans_assoc]
        congr 1
        apply Iso.ext
        simp only [compositeTrivialization_hom, Iso.trans_hom, whiskerLeftIso_hom,
          whiskerLeft_comp, Category.assoc]
      _ = α_ (f x) (wordValue f xs) (wordValue f ys) ≪≫
          compositeTrivialization (T x)
            (compositeTrivialization (wordTrivialization T xs) (wordTrivialization T ys)) := by
        rw [ih]
      _ = _ := (compositeTrivialization_assoc (T x)
        (wordTrivialization T xs) (wordTrivialization T ys)).symm

/-- The two actual orientations of the same chosen loop equivalence. -/
def signedLetter (e : a ≌ a) : Bool → (a ⟶ a)
  | true => e.hom
  | false => e.inv

/-- A forward trivialization supplies the inverse by its original unit cap. -/
def signedLetterTrivialization (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    (s : Bool) → signedLetter e s ≅ 𝟙 a
  | true => T
  | false => inverseTrivialization e T

/-- Trivialize every signed word using the same original adjoint equivalence. -/
def signedWordTrivialization (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (xs : List Bool) :
    wordValue (signedLetter e) xs ≅ 𝟙 a :=
  wordTrivialization (signedLetterTrivialization e T) xs

/-- The signed-word extension satisfies the complete multiplication equation. -/
theorem signedWordTrivialization_composition (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    (xs ys : List Bool) :
    wordComposition (signedLetter e) xs ys ≪≫ signedWordTrivialization e T (xs ++ ys) =
      compositeTrivialization (signedWordTrivialization e T xs)
        (signedWordTrivialization e T ys) :=
  wordTrivialization_composition (signedLetterTrivialization e T) xs ys

end CategoryTheory.Bicategory.CoherentLoop
