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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Words

/-!
# The full original composition equations for interpreted loop words

The three-word and both unit equations here are equalities of the whole
isomorphisms in the original endomorphism category. In particular, interpreting
the structural word diagram retains the original bicategory associator and
both original unitors.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory

universe w v u l

variable {B : Type u} [Bicategory.{w, v} B] {a : B} {L : Type l}

/-- Interpreting a formal left whisker retains the original bicategory left whisker. -/
theorem wordFunctor_map_whiskerLeft (f : L → (a ⟶ a)) (X : FreeMonoidalCategory L)
    {Y Z : FreeMonoidalCategory L} (t : Y ⟶ Z) :
    (wordFunctor f).map (MonoidalCategory.whiskerLeft X t) =
      (wordFunctor f).obj X ◁ (wordFunctor f).map t := by
  induction t using Quotient.inductionOn with
  | _ t => rfl

/-- Interpreting a formal right whisker retains the original bicategory right whisker. -/
theorem wordFunctor_map_whiskerRight (f : L → (a ⟶ a))
    {X Y : FreeMonoidalCategory L} (t : X ⟶ Y) (Z : FreeMonoidalCategory L) :
    (wordFunctor f).map (MonoidalCategory.whiskerRight t Z) =
      (wordFunctor f).map t ▷ (wordFunctor f).obj Z := by
  induction t using Quotient.inductionOn with
  | _ t => rfl

/-- The word interpretation uses the original associator, without replacing its map. -/
theorem wordFunctor_map_associator (f : L → (a ⟶ a)) (X Y Z : FreeMonoidalCategory L) :
    (wordFunctor f).map (MonoidalCategory.associator X Y Z).hom =
      (α_ ((wordFunctor f).obj X) ((wordFunctor f).obj Y) ((wordFunctor f).obj Z)).hom := rfl

/-- The word interpretation uses the original left unitor. -/
theorem wordFunctor_map_leftUnitor (f : L → (a ⟶ a)) (X : FreeMonoidalCategory L) :
    (wordFunctor f).map (MonoidalCategory.leftUnitor X).hom =
      (λ_ ((wordFunctor f).obj X)).hom := rfl

/-- The word interpretation uses the original right unitor. -/
theorem wordFunctor_map_rightUnitor (f : L → (a ⟶ a)) (X : FreeMonoidalCategory L) :
    (wordFunctor f).map (MonoidalCategory.rightUnitor X).hom =
      (ρ_ ((wordFunctor f).obj X)).hom := rfl

/-- The first letter is composed through the original associator and left whisker. -/
theorem wordComposition_cons (f : L → (a ⟶ a)) (x : L) (xs ys : List L) :
    wordComposition f (x :: xs) ys =
      α_ (f x) (wordValue f xs) (wordValue f ys) ≪≫
        whiskerLeftIso (f x) (wordComposition f xs ys) := by
  apply Iso.ext
  change (wordFunctor f).map
      ((MonoidalCategory.associator (FreeMonoidalCategory.of x) (Word.bracket xs) (Word.bracket ys)).hom ≫
        MonoidalCategory.whiskerLeft (FreeMonoidalCategory.of x) (Word.merge xs ys).hom) =
    (α_ (f x) (wordValue f xs) (wordValue f ys)).hom ≫ f x ◁ (wordFunctor f).map (Word.merge xs ys).hom
  rw [Functor.map_comp, wordFunctor_map_associator, wordFunctor_map_whiskerLeft] <;> rfl

/-- The interpreted comparison satisfies the complete three-word associativity equation. -/
theorem wordComposition_associativity (f : L → (a ⟶ a)) (xs ys zs : List L) :
    whiskerRightIso (wordComposition f xs ys) (wordValue f zs) ≪≫
        wordComposition f (xs ++ ys) zs ≪≫ wordAssociationTransport f xs ys zs =
      α_ (wordValue f xs) (wordValue f ys) (wordValue f zs) ≪≫
        whiskerLeftIso (wordValue f xs) (wordComposition f ys zs) ≪≫
          wordComposition f xs (ys ++ zs) := by
  apply Iso.ext
  change ((wordFunctor f).map (Word.merge xs ys).hom ▷ wordValue f zs) ≫
      (wordFunctor f).map (Word.merge (xs ++ ys) zs).hom ≫
        (wordFunctor f).map (eqToIso (congrArg Word.bracket (List.append_assoc xs ys zs))).hom =
    (α_ (wordValue f xs) (wordValue f ys) (wordValue f zs)).hom ≫
      wordValue f xs ◁ (wordFunctor f).map (Word.merge ys zs).hom ≫
        (wordFunctor f).map (Word.merge xs (ys ++ zs)).hom
  have h := congrArg (fun i => (wordFunctor f).map i.hom)
    (Word.merge_associativity xs ys zs)
  simp only [Iso.trans_hom, Functor.map_comp, MonoidalCategory.whiskerRightIso_hom,
    MonoidalCategory.whiskerLeftIso_hom, wordFunctor_map_whiskerRight,
    wordFunctor_map_whiskerLeft, wordFunctor_map_associator] at h
  exact h

/-- The interpreted empty first word has the complete original left-unit route. -/
theorem wordComposition_left_unit (f : L → (a ⟶ a)) (xs : List L) :
    wordComposition f [] xs = λ_ (wordValue f xs) := by
  apply Iso.ext
  exact wordFunctor_map_leftUnitor f (Word.bracket xs)

/-- The interpreted empty last word has the complete original right-unit route. -/
theorem wordComposition_right_unit (f : L → (a ⟶ a)) (xs : List L) :
    wordComposition f xs [] ≪≫ wordRightUnitTransport f xs = ρ_ (wordValue f xs) := by
  apply Iso.ext
  change (wordFunctor f).map (Word.merge xs []).hom ≫
      (wordFunctor f).map (eqToIso (congrArg Word.bracket (List.append_nil xs))).hom =
    (ρ_ (wordValue f xs)).hom
  have h := congrArg (fun i => (wordFunctor f).map i.hom) (Word.merge_right_unit xs)
  change (wordFunctor f).map
      ((Word.merge xs []).hom ≫ (eqToIso (congrArg Word.bracket (List.append_nil xs))).hom) =
    (wordFunctor f).map (MonoidalCategory.rightUnitor (Word.bracket xs)).hom at h
  rw [Functor.map_comp] at h
  exact h.trans (wordFunctor_map_rightUnitor f (Word.bracket xs))

/-- The source-association transport is the actual equality transport of interpreted words. -/
theorem wordAssociationTransport_eqToIso (f : L → (a ⟶ a)) (xs ys zs : List L) :
    wordAssociationTransport f xs ys zs =
      eqToIso (congrArg (wordValue f) (List.append_assoc xs ys zs)) :=
  eqToIso_map (wordFunctor f) (congrArg Word.bracket (List.append_assoc xs ys zs))

/-- The nullary endpoint transport is the actual equality transport of interpreted words. -/
theorem wordRightUnitTransport_eqToIso (f : L → (a ⟶ a)) (xs : List L) :
    wordRightUnitTransport f xs = eqToIso (congrArg (wordValue f) (List.append_nil xs)) :=
  eqToIso_map (wordFunctor f) (congrArg Word.bracket (List.append_nil xs))

end CategoryTheory.Bicategory.CoherentLoop
