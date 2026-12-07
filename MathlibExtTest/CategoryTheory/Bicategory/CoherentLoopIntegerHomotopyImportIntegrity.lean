/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerComposition
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerFunctor
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerPseudofunctor
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerTrivialization
import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerIndices
import MathlibExt.CategoryTheory.Bicategory.HomotopyCategory
import MathlibExtTest.CategoryTheory.Bicategory.HomotopyCategoryProper
import MathlibExtTest.CategoryTheory.Bicategory.CoherentLoopReductionIntegrity
import MathlibExtTest.CategoryTheory.Bicategory.CoherentLoopCompleteImportIntegrity

/-!
# Complete integer-loop and original homotopy-category consumers

The integer interpretation uses the given adjoint equivalence, its literal
forward and inverse one-cells, both whole chosen caps, and the chronological
reduction comparisons. The generic quotient keeps the original objects and
identifies one-cells only through invertible two-cells. These consumers retain
independent bicategory universes and import all three complete original/base
clients. The final examples apply the actual integer pseudofunctor and derived
trivialization to that quotient.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace CategoryTheory.Bicategory.CoherentLoop.IntegerHomotopyImportIntegrity

open CategoryTheory Category Bicategory Reduction
open IdentityLoop.UnitNormalization

universe w v u w' v' u' wC uC

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

-- All public source interfaces, including the whole native constructors.
#check CategoryTheory.Bicategory.CoherentLoop.Reduction.CancelPath.retype
#check CategoryTheory.Bicategory.CoherentLoop.Reduction.CancelPath.integerPath
#check CategoryTheory.Bicategory.CoherentLoop.Reduction.CancelPath.integerLeftPath
#check CategoryTheory.Bicategory.CoherentLoop.Reduction.CancelPath.integerRightPath
#check CategoryTheory.Bicategory.CoherentLoop.cancelPathIso_retype
#check CategoryTheory.Bicategory.CoherentLoop.cancelPathIso_integerPath
#check CategoryTheory.Bicategory.CoherentLoop.integerPath_associativity
#check CategoryTheory.Bicategory.CoherentLoop.integerWordValue
#check CategoryTheory.Bicategory.CoherentLoop.integerWordComposition
#check CategoryTheory.Bicategory.CoherentLoop.integerWordComposition_associativity
#check CategoryTheory.Bicategory.CoherentLoop.integerWordUnit
#check CategoryTheory.Bicategory.CoherentLoop.wordComposition_transport_left
#check CategoryTheory.Bicategory.CoherentLoop.wordComposition_transport_right
#check CategoryTheory.Bicategory.CoherentLoop.integerWordComposition_left_unit
#check CategoryTheory.Bicategory.CoherentLoop.integerWordComposition_right_unit
#check CategoryTheory.Bicategory.CoherentLoop.IntegerLetters
#check CategoryTheory.Bicategory.CoherentLoop.integerWordFunctor
#check CategoryTheory.Bicategory.CoherentLoop.integerWordFunctorCore
#check CategoryTheory.Bicategory.CoherentLoop.integerWordFunctorMonoidal
#check CategoryTheory.Bicategory.CoherentLoop.integerWordFunctor_muIso
#check CategoryTheory.Bicategory.CoherentLoop.integerWordFunctor_epsilonIso
#check CategoryTheory.Bicategory.CoherentLoop.trimWordValue
#check CategoryTheory.Bicategory.CoherentLoop.wordTailIso
#check CategoryTheory.Bicategory.CoherentLoop.integerValue
#check CategoryTheory.Bicategory.CoherentLoop.integerValue_zero
#check CategoryTheory.Bicategory.CoherentLoop.integerValue_one
#check CategoryTheory.Bicategory.CoherentLoop.integerValue_neg_one
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctor
#check CategoryTheory.Bicategory.CoherentLoop.integerTailIso
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctorMonoidal
#check CategoryTheory.Bicategory.CoherentLoop.integerComposition
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctor_muIso
#check CategoryTheory.Bicategory.CoherentLoop.integerUnit
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctor_epsilonIso
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctor_generator
#check CategoryTheory.Bicategory.CoherentLoop.integerFunctor_inverse_generator
#check CategoryTheory.Bicategory.CoherentLoop.integerComposition_one_neg_one
#check CategoryTheory.Bicategory.CoherentLoop.integerComposition_neg_one_one
#check CategoryTheory.Bicategory.CoherentLoop.monoidalEndLaxFunctor
#check CategoryTheory.Bicategory.CoherentLoop.monoidalEndPseudofunctor
#check CategoryTheory.Bicategory.CoherentLoop.IntegerLoopBicategory
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor_object
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor_generator
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor_inverse_generator
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor_mapComp
#check CategoryTheory.Bicategory.CoherentLoop.integerPseudofunctor_mapId
#check CategoryTheory.Bicategory.CoherentLoop.signedLetterTrivialization_cap
#check CategoryTheory.Bicategory.CoherentLoop.signedWordTrivialization_head_cancel
#check CategoryTheory.Bicategory.CoherentLoop.signedWordTrivialization_step
#check CategoryTheory.Bicategory.CoherentLoop.signedWordTrivialization_path
#check CategoryTheory.Bicategory.CoherentLoop.signedWordTrivialization_normalize
#check CategoryTheory.Bicategory.CoherentLoop.integerWordTrivialization
#check CategoryTheory.Bicategory.CoherentLoop.integerWordTrivialization_composition
#check CategoryTheory.Bicategory.CoherentLoop.compositeTrivialization_precompose
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization_composition
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization_transport
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization_zero
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization_one
#check CategoryTheory.Bicategory.CoherentLoop.integerTrivialization_neg_one
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_zero
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_one
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_neg_one
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_unitValue
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_inverseGenerator
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_unit
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_tensor
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_of_track
#check CategoryTheory.Bicategory.CoherentLoop.integerLetterIndex_injective
#check CategoryTheory.Bicategory.HomotopyCategory
#check CategoryTheory.Bicategory.HomotopyCategory.Hom
#check CategoryTheory.Bicategory.HomotopyCategory.comp
#check CategoryTheory.Bicategory.HomotopyCategory.category
#check CategoryTheory.Bicategory.HomotopyCategory.homMk
#check CategoryTheory.Bicategory.HomotopyCategory.obj_mk
#check CategoryTheory.Bicategory.HomotopyCategory.homMk_id
#check CategoryTheory.Bicategory.HomotopyCategory.homMk_comp
#check CategoryTheory.Bicategory.HomotopyCategory.homMk_eq_iff
#check CategoryTheory.Bicategory.HomotopyCategory.isoOfHomMkEq
#check CategoryTheory.Bicategory.HomotopyCategory.iso
#check CategoryTheory.Bicategory.HomotopyCategory.iso_hom
#check CategoryTheory.Bicategory.HomotopyCategory.iso_inv
#check CategoryTheory.Bicategory.HomotopyCategory.representative
#check CategoryTheory.Bicategory.HomotopyCategory.homMk_representative
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfClassInverse
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfClassInverse_hom
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfClassInverse_inv
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfIsIso
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfIsIso_hom
#check CategoryTheory.Bicategory.HomotopyCategory.equivalenceOfIsIso_inv
#check CategoryTheory.Bicategory.HomotopyCategory.isIso_homMk_iff
#check CategoryTheory.Bicategory.HomotopyCategory.map
#check CategoryTheory.Bicategory.HomotopyCategory.map_obj_mk
#check CategoryTheory.Bicategory.HomotopyCategory.map_homMk
#check CategoryTheory.Bicategory.HomotopyCategory.map_homMk_eq
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalObjects
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalComposition
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalIso
#check CategoryTheory.Bicategory.HomotopyCategoryProper.specifiedInverse
#check CategoryTheory.Bicategory.HomotopyCategoryProper.leftTriangle
#check CategoryTheory.Bicategory.HomotopyCategoryProper.rightTriangle
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalForward
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalMap
#check CategoryTheory.Bicategory.HomotopyCategoryProper.originalMappedComposition
#check CategoryTheory.Bicategory.HomotopyCategoryProper.point
#check CategoryTheory.Bicategory.HomotopyCategoryProper.emptyCell
#check CategoryTheory.Bicategory.HomotopyCategoryProper.unitCell
#check CategoryTheory.Bicategory.HomotopyCategoryProper.ordinaryTwoCell
#check CategoryTheory.Bicategory.HomotopyCategoryProper.ordinaryTwoCell_not_isIso
#check CategoryTheory.Bicategory.HomotopyCategoryProper.emptyClass_ne_unitClass

section ChronologicalComparisons

example {xs xs' ys ys' : List Bool} (h : xs = xs') (k : ys = ys')
    (p : CancelPath xs ys) : CancelPath xs' ys' := p.retype h k

example (m n : ℤ) :
    CancelPath (integerWord m ++ integerWord n) (integerWord (m + n)) :=
  CancelPath.integerPath m n

example (m n k : ℤ) :
    CancelPath ((integerWord m ++ integerWord n) ++ integerWord k)
      (integerWord ((m + n) + k)) :=
  CancelPath.integerLeftPath m n k

example (m n k : ℤ) :
    CancelPath (integerWord m ++ (integerWord n ++ integerWord k))
      (integerWord (m + (n + k))) :=
  CancelPath.integerRightPath m n k

example (e : a ≌ a) {xs xs' ys ys' : List Bool}
    (h : xs = xs') (k : ys = ys') (p : CancelPath xs ys) :
    cancelPathIso e (p.retype h k) = eqToIso (congrArg (loopWordValue e) h.symm) ≪≫
      cancelPathIso e p ≪≫ eqToIso (congrArg (loopWordValue e) k) :=
  cancelPathIso_retype e h k p

example (e : a ≌ a) (m n : ℤ) :
    cancelPathIso e (CancelPath.integerPath m n) =
      normalizeWord e (integerWord m ++ integerWord n) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_integerWord_append m n)) :=
  cancelPathIso_integerPath e m n

example (e : a ≌ a) (m n k : ℤ) :
    cancelPathIso e (CancelPath.integerLeftPath m n k) ≪≫
        eqToIso (congrArg (fun z => loopWordValue e (integerWord z)) (add_assoc m n k)) =
      eqToIso (congrArg (loopWordValue e)
        (List.append_assoc (integerWord m) (integerWord n) (integerWord k))) ≪≫
          cancelPathIso e (CancelPath.integerRightPath m n k) :=
  integerPath_associativity e m n k

example (e : a ≌ a) (m n k : ℤ) :
    whiskerRightIso (integerWordComposition e m n) (integerWordValue e k) ≪≫
        integerWordComposition e (m + n) k ≪≫
          eqToIso (congrArg (integerWordValue e) (add_assoc m n k)) =
      α_ (integerWordValue e m) (integerWordValue e n) (integerWordValue e k) ≪≫
        whiskerLeftIso (integerWordValue e m) (integerWordComposition e n k) ≪≫
          integerWordComposition e m (n + k) :=
  integerWordComposition_associativity e m n k

example (e : a ≌ a) {xs xs' : List Bool} (h : xs = xs') (ys : List Bool) :
    whiskerRightIso (eqToIso (congrArg (loopWordValue e) h)) (loopWordValue e ys) ≪≫
        wordComposition (signedLetter e) xs' ys =
      wordComposition (signedLetter e) xs ys ≪≫
        eqToIso (congrArg (loopWordValue e) (congrArg (fun z => z ++ ys) h)) :=
  wordComposition_transport_left e h ys

example (e : a ≌ a) (xs : List Bool) {ys ys' : List Bool} (h : ys = ys') :
    whiskerLeftIso (loopWordValue e xs) (eqToIso (congrArg (loopWordValue e) h)) ≪≫
        wordComposition (signedLetter e) xs ys' =
      wordComposition (signedLetter e) xs ys ≪≫
        eqToIso (congrArg (loopWordValue e) (congrArg (List.append xs) h)) :=
  wordComposition_transport_right e xs h

example (e : a ≌ a) (n : ℤ) :
    whiskerRightIso (integerWordUnit e) (integerWordValue e n) ≪≫
        integerWordComposition e 0 n ≪≫ eqToIso (congrArg (integerWordValue e) (zero_add n)) =
      λ_ (integerWordValue e n) :=
  integerWordComposition_left_unit e n

example (e : a ≌ a) (n : ℤ) :
    whiskerLeftIso (integerWordValue e n) (integerWordUnit e) ≪≫
        integerWordComposition e n 0 ≪≫ eqToIso (congrArg (integerWordValue e) (add_zero n)) =
      ρ_ (integerWordValue e n) :=
  integerWordComposition_right_unit e n

end ChronologicalComparisons

section WholeMonoidalFunctor

example (e : a ≌ a) : IntegerLetters ⥤ EndMonoidal a := integerWordFunctor e
example (e : a ≌ a) : (integerWordFunctor e).CoreMonoidal := integerWordFunctorCore e
example (e : a ≌ a) : (integerWordFunctor e).Monoidal := integerWordFunctorMonoidal e
example (e : a ≌ a) : IntegerLetters ⥤ EndMonoidal a := integerFunctor e
example (e : a ≌ a) : (integerFunctor e).Monoidal := integerFunctorMonoidal e
example (e : a ≌ a) : integerWordFunctor e ≅ integerFunctor e := integerTailIso e

example (e : a ≌ a) (xs : List Bool) :
    loopWordValue e xs ≅ trimWordValue e xs := wordTailIso e xs

example (e : a ≌ a) (X Y : IntegerLetters) :
    Functor.Monoidal.μIso (integerWordFunctor e) X Y =
      integerWordComposition e X.as.toAdd Y.as.toAdd :=
  integerWordFunctor_muIso e X Y

example (e : a ≌ a) :
    Functor.Monoidal.εIso (integerWordFunctor e) = integerWordUnit e :=
  integerWordFunctor_epsilonIso e

example (e : a ≌ a) (X Y : IntegerLetters) :
    Functor.Monoidal.μIso (integerFunctor e) X Y =
      integerComposition e X.as.toAdd Y.as.toAdd :=
  integerFunctor_muIso e X Y

example (e : a ≌ a) (X Y : IntegerLetters) :
    (Functor.Monoidal.μIso (integerFunctor e) X Y).hom =
      (integerComposition e X.as.toAdd Y.as.toAdd).hom :=
  congrArg Iso.hom (integerFunctor_muIso e X Y)

example (e : a ≌ a) (X Y : IntegerLetters) :
    (Functor.Monoidal.μIso (integerFunctor e) X Y).inv =
      (integerComposition e X.as.toAdd Y.as.toAdd).inv :=
  congrArg Iso.inv (integerFunctor_muIso e X Y)

example (e : a ≌ a) : Functor.Monoidal.εIso (integerFunctor e) = integerUnit e :=
  integerFunctor_epsilonIso e

example (e : a ≌ a) :
    (Functor.Monoidal.εIso (integerFunctor e)).hom = (integerUnit e).hom :=
  congrArg Iso.hom (integerFunctor_epsilonIso e)

example (e : a ≌ a) :
    (Functor.Monoidal.εIso (integerFunctor e)).inv = (integerUnit e).inv :=
  congrArg Iso.inv (integerFunctor_epsilonIso e)

example (e : a ≌ a) (X : IntegerLetters) :
    (integerFunctor e).map (𝟙 X) = 𝟙 ((integerFunctor e).obj X) :=
  (integerFunctor e).map_id X

example (e : a ≌ a) {X Y Z : IntegerLetters} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (integerFunctor e).map (f ≫ g) = (integerFunctor e).map f ≫ (integerFunctor e).map g :=
  (integerFunctor e).map_comp f g

example (e : a ≌ a) : integerValue e 0 = 𝟙 a := integerValue_zero e
example (e : a ≌ a) : integerValue e 1 = e.hom := integerValue_one e
example (e : a ≌ a) : integerValue e (-1) = e.inv := integerValue_neg_one e

example (e : a ≌ a) :
    (integerFunctor e).obj ⟨Multiplicative.ofAdd 1⟩ = e.hom :=
  integerFunctor_generator e

example (e : a ≌ a) :
    (integerFunctor e).obj ⟨Multiplicative.ofAdd (-1)⟩ = e.inv :=
  integerFunctor_inverse_generator e

example (e : a ≌ a) : HEq (integerComposition e 1 (-1)) e.unit.symm :=
  integerComposition_one_neg_one e

example (e : a ≌ a) : HEq (integerComposition e (-1) 1) e.counit :=
  integerComposition_neg_one_one e

end WholeMonoidalFunctor

section WholePseudofunctor

section MonoidalLift

variable {C : Type uC} [Category.{wC} C] [MonoidalCategory C]

example (F : C ⥤ EndMonoidal a) [F.LaxMonoidal] : MonoidalSingleObj C ⥤ᴸ B :=
  monoidalEndLaxFunctor F

example (F : C ⥤ EndMonoidal a) [F.Monoidal] : MonoidalSingleObj C ⥤ᵖ B :=
  monoidalEndPseudofunctor F

end MonoidalLift

example (e : a ≌ a) : IntegerLoopBicategory ⥤ᵖ B := integerPseudofunctor e

example (e : a ≌ a) (x : IntegerLoopBicategory) :
    (integerPseudofunctor e).obj x = a := integerPseudofunctor_object e x

example (e : a ≌ a) :
    (integerPseudofunctor e).map
      (X := MonoidalSingleObj.star IntegerLetters) (Y := MonoidalSingleObj.star IntegerLetters)
      (Discrete.mk (Multiplicative.ofAdd 1)) = e.hom :=
  integerPseudofunctor_generator e

example (e : a ≌ a) :
    (integerPseudofunctor e).map
      (X := MonoidalSingleObj.star IntegerLetters) (Y := MonoidalSingleObj.star IntegerLetters)
      (Discrete.mk (Multiplicative.ofAdd (-1))) = e.inv :=
  integerPseudofunctor_inverse_generator e

example (e : a ≌ a) (m n : IntegerLetters) :
    (integerPseudofunctor e).mapComp
      (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
      (c := MonoidalSingleObj.star IntegerLetters) m n =
        (integerComposition e m.as.toAdd n.as.toAdd).symm :=
  integerPseudofunctor_mapComp e m n

example (e : a ≌ a) (m n : IntegerLetters) :
    ((integerPseudofunctor e).mapComp
      (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
      (c := MonoidalSingleObj.star IntegerLetters) m n).hom =
        (integerComposition e m.as.toAdd n.as.toAdd).inv :=
  congrArg Iso.hom (integerPseudofunctor_mapComp e m n)

example (e : a ≌ a) (m n : IntegerLetters) :
    ((integerPseudofunctor e).mapComp
      (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
      (c := MonoidalSingleObj.star IntegerLetters) m n).inv =
        (integerComposition e m.as.toAdd n.as.toAdd).hom :=
  congrArg Iso.inv (integerPseudofunctor_mapComp e m n)

example (e : a ≌ a) (x : IntegerLoopBicategory) :
    (integerPseudofunctor e).mapId x = (integerUnit e).symm :=
  integerPseudofunctor_mapId e x

example (e : a ≌ a) (x : IntegerLoopBicategory) :
    ((integerPseudofunctor e).mapId x).hom = (integerUnit e).inv :=
  congrArg Iso.hom (integerPseudofunctor_mapId e x)

example (e : a ≌ a) (x : IntegerLoopBicategory) :
    ((integerPseudofunctor e).mapId x).inv = (integerUnit e).hom :=
  congrArg Iso.inv (integerPseudofunctor_mapId e x)

example (e : a ≌ a) {x y : IntegerLoopBicategory} (m : x ⟶ y) :
    (integerPseudofunctor e).map₂ (𝟙 m) = 𝟙 ((integerPseudofunctor e).map m) :=
  (integerPseudofunctor e).map₂_id m

example (e : a ≌ a) {x y : IntegerLoopBicategory} {m n k : x ⟶ y}
    (η : m ⟶ n) (θ : n ⟶ k) :
    (integerPseudofunctor e).map₂ (η ≫ θ) =
      (integerPseudofunctor e).map₂ η ≫ (integerPseudofunctor e).map₂ θ :=
  (integerPseudofunctor e).map₂_comp η θ

end WholePseudofunctor

section WholeTrivialization

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (s : Bool) :
    compositeTrivialization (signedLetterTrivialization e T s)
      (signedLetterTrivialization e T (!s)) = signedCap e s :=
  signedLetterTrivialization_cap e T s

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (s : Bool) (xs : List Bool) :
    signedWordTrivialization e T (s :: (!s) :: xs) =
      cancelTail (signedCap e s) (loopWordValue e xs) ≪≫ signedWordTrivialization e T xs :=
  signedWordTrivialization_head_cancel e T s xs

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) {xs ys : List Bool} (t : CancelStep xs ys) :
    signedWordTrivialization e T xs = cancelStepIso e t ≪≫ signedWordTrivialization e T ys :=
  signedWordTrivialization_step e T t

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) {xs ys : List Bool} (p : CancelPath xs ys) :
    signedWordTrivialization e T xs = cancelPathIso e p ≪≫ signedWordTrivialization e T ys :=
  signedWordTrivialization_path e T p

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (xs : List Bool) :
    signedWordTrivialization e T xs =
      normalizeWord e xs ≪≫ signedWordTrivialization e T (reduceWord xs) :=
  signedWordTrivialization_normalize e T xs

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (n : ℤ) :
    integerWordValue e n ≅ 𝟙 a := integerWordTrivialization e T n

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (m n : ℤ) :
    integerWordComposition e m n ≪≫ integerWordTrivialization e T (m + n) =
      compositeTrivialization (integerWordTrivialization e T m) (integerWordTrivialization e T n) :=
  integerWordTrivialization_composition e T m n

example {f f' g g' : a ⟶ a} (i : f ≅ f') (j : g ≅ g')
    (L : f' ≅ 𝟙 a) (M : g' ≅ 𝟙 a) :
    (whiskerRightIso i g ≪≫ whiskerLeftIso f' j) ≪≫ compositeTrivialization L M =
      compositeTrivialization (i ≪≫ L) (j ≪≫ M) :=
  compositeTrivialization_precompose i j L M

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (n : ℤ) :
    integerValue e n ≅ 𝟙 a := integerTrivialization e T n

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (m n : ℤ) :
    integerComposition e m n ≪≫ integerTrivialization e T (m + n) =
      compositeTrivialization (integerTrivialization e T m) (integerTrivialization e T n) :=
  integerTrivialization_composition e T m n

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) {m n : ℤ} (h : m = n) :
    (eqToIso (congrArg (integerValue e) h)).symm ≪≫ integerTrivialization e T m =
      integerTrivialization e T n :=
  integerTrivialization_transport e T h

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    integerTrivialization e T 0 = (integerUnit e).symm := integerTrivialization_zero e T

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    (eqToIso (integerValue_one e)).symm ≪≫ integerTrivialization e T 1 = T :=
  integerTrivialization_one e T

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    (eqToIso (integerValue_neg_one e)).symm ≪≫ integerTrivialization e T (-1) =
      inverseTrivialization e T :=
  integerTrivialization_neg_one e T

end WholeTrivialization

section ActualIntegerIndices

example : integerLetterIndex (Discrete.mk (Multiplicative.ofAdd 0)) = 0 := integerLetterIndex_zero
example : integerLetterIndex (Discrete.mk (Multiplicative.ofAdd 1)) = 1 := integerLetterIndex_one
example : integerLetterIndex (Discrete.mk (Multiplicative.ofAdd (-1))) = -1 := integerLetterIndex_neg_one
example : integerLetterIndex (Discrete.mk (1 : Multiplicative ℤ)) = 0 := integerLetterIndex_unitValue
example : integerLetterIndex (Discrete.mk ((Multiplicative.ofAdd 1)⁻¹)) = -1 :=
  integerLetterIndex_inverseGenerator

example : integerLetterIndex (MonoidalCategory.tensorUnit (Discrete (Multiplicative ℤ))) = 0 :=
  integerLetterIndex_unit

example (m n : Discrete (Multiplicative ℤ)) :
    integerLetterIndex (MonoidalCategory.tensorObj m n) = integerLetterIndex m + integerLetterIndex n :=
  integerLetterIndex_tensor m n

example {m n : Discrete (Multiplicative ℤ)} (η : m ⟶ n) :
    integerLetterIndex m = integerLetterIndex n := integerLetterIndex_of_track η

example : Function.Injective integerLetterIndex := integerLetterIndex_injective

end ActualIntegerIndices

section OriginalHomotopyCategory

variable {b c : B}

example (x : B) : (HomotopyCategory.mk x).obj = x := HomotopyCategory.obj_mk x
example : Category.{v} (HomotopyCategory B) := HomotopyCategory.category

example (f : a ⟶ b) : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b :=
  HomotopyCategory.homMk f

example (f : a ⟶ b) (g : b ⟶ c) :
    HomotopyCategory.homMk (f ≫ g) = HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g :=
  HomotopyCategory.homMk_comp f g

example (f g : a ⟶ b) :
    HomotopyCategory.homMk f = HomotopyCategory.homMk g ↔ Nonempty (f ≅ g) :=
  HomotopyCategory.homMk_eq_iff f g

example (f g : a ⟶ b) (h : HomotopyCategory.homMk f = HomotopyCategory.homMk g) : f ≅ g :=
  HomotopyCategory.isoOfHomMkEq f g h

example (e : a ≌ b) : HomotopyCategory.mk a ≅ HomotopyCategory.mk b :=
  HomotopyCategory.iso e

example (e : a ≌ b) : (HomotopyCategory.iso e).hom = HomotopyCategory.homMk e.hom :=
  HomotopyCategory.iso_hom e

example (e : a ≌ b) : (HomotopyCategory.iso e).inv = HomotopyCategory.homMk e.inv :=
  HomotopyCategory.iso_inv e

example (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) : a ⟶ b :=
  HomotopyCategory.representative f

example (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    HomotopyCategory.homMk (HomotopyCategory.representative f) = f :=
  HomotopyCategory.homMk_representative f

example (f : a ⟶ b) (g : b ⟶ a)
    (unit : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : HomotopyCategory.homMk g ≫ HomotopyCategory.homMk f = 𝟙 (HomotopyCategory.mk b)) :
    a ≌ b := HomotopyCategory.equivalenceOfClassInverse f g unit counit

example (f : a ⟶ b) (g : b ⟶ a)
    (unit : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : HomotopyCategory.homMk g ≫ HomotopyCategory.homMk f = 𝟙 (HomotopyCategory.mk b)) :
    (HomotopyCategory.equivalenceOfClassInverse f g unit counit).hom = f :=
  HomotopyCategory.equivalenceOfClassInverse_hom f g unit counit

example (f : a ⟶ b) (g : b ⟶ a)
    (unit : HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g = 𝟙 (HomotopyCategory.mk a))
    (counit : HomotopyCategory.homMk g ≫ HomotopyCategory.homMk f = 𝟙 (HomotopyCategory.mk b)) :
    (HomotopyCategory.equivalenceOfClassInverse f g unit counit).inv = g :=
  HomotopyCategory.equivalenceOfClassInverse_inv f g unit counit

example (f : a ⟶ b) [IsIso (HomotopyCategory.homMk f)] : a ≌ b :=
  HomotopyCategory.equivalenceOfIsIso f

example (f : a ⟶ b) [IsIso (HomotopyCategory.homMk f)] :
    (HomotopyCategory.equivalenceOfIsIso f).hom = f := HomotopyCategory.equivalenceOfIsIso_hom f

example (f : a ⟶ b) [IsIso (HomotopyCategory.homMk f)] :
    (HomotopyCategory.equivalenceOfIsIso f).inv =
      HomotopyCategory.representative (inv (HomotopyCategory.homMk f)) :=
  HomotopyCategory.equivalenceOfIsIso_inv f

example (f : a ⟶ b) :
    IsIso (HomotopyCategory.homMk f) ↔ ∃ e : a ≌ b, e.hom = f :=
  HomotopyCategory.isIso_homMk_iff f

variable {D : Type u'} [Bicategory.{w', v'} D]

example (F : B ⥤ᵖ D) : HomotopyCategory B ⥤ HomotopyCategory D := HomotopyCategory.map F

example (F : B ⥤ᵖ D) (x : B) :
    (HomotopyCategory.map F).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (F.obj x) :=
  HomotopyCategory.map_obj_mk F x

example (F : B ⥤ᵖ D) (f : a ⟶ b) :
    (HomotopyCategory.map F).map (HomotopyCategory.homMk f) = HomotopyCategory.homMk (F.map f) :=
  HomotopyCategory.map_homMk F f

example (F : B ⥤ᵖ D) {f g : a ⟶ b} (i : f ≅ g) :
    (HomotopyCategory.map F).map (HomotopyCategory.homMk f) =
      (HomotopyCategory.map F).map (HomotopyCategory.homMk g) :=
  HomotopyCategory.map_homMk_eq F i

example : ¬ IsIso HomotopyCategoryProper.ordinaryTwoCell :=
  HomotopyCategoryProper.ordinaryTwoCell_not_isIso

example : HomotopyCategory.homMk HomotopyCategoryProper.emptyCell ≠
    HomotopyCategory.homMk HomotopyCategoryProper.unitCell :=
  HomotopyCategoryProper.emptyClass_ne_unitClass

end OriginalHomotopyCategory

section IntegerClassProjection

example (e : a ≌ a) : HomotopyCategory IntegerLoopBicategory ⥤ HomotopyCategory B :=
  HomotopyCategory.map (integerPseudofunctor e)

example (e : a ≌ a) (x : IntegerLoopBicategory) :
    (HomotopyCategory.map (integerPseudofunctor e)).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk a := rfl

example (e : a ≌ a) {x y : IntegerLoopBicategory} (m : x ⟶ y) :
    (HomotopyCategory.map (integerPseudofunctor e)).map (HomotopyCategory.homMk m) =
      HomotopyCategory.homMk ((integerPseudofunctor e).map m) :=
  HomotopyCategory.map_homMk (integerPseudofunctor e) m

example (e : a ≌ a) :
    (HomotopyCategory.map (integerPseudofunctor e)).map
      (HomotopyCategory.homMk (B := IntegerLoopBicategory)
        (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
        (Discrete.mk (Multiplicative.ofAdd 1))) = HomotopyCategory.homMk e.hom := by
  rw [HomotopyCategory.map_homMk, integerPseudofunctor_generator]

example (e : a ≌ a) :
    (HomotopyCategory.map (integerPseudofunctor e)).map
      (HomotopyCategory.homMk (B := IntegerLoopBicategory)
        (a := MonoidalSingleObj.star IntegerLetters) (b := MonoidalSingleObj.star IntegerLetters)
        (Discrete.mk (Multiplicative.ofAdd (-1)))) = HomotopyCategory.homMk e.inv := by
  rw [HomotopyCategory.map_homMk, integerPseudofunctor_inverse_generator]

example (e : a ≌ a) :
    HomotopyCategory.homMk e.hom ≫ HomotopyCategory.homMk e.inv = 𝟙 (HomotopyCategory.mk a) :=
  (HomotopyCategory.iso e).hom_inv_id

example (e : a ≌ a) :
    HomotopyCategory.homMk e.inv ≫ HomotopyCategory.homMk e.hom = 𝟙 (HomotopyCategory.mk a) :=
  (HomotopyCategory.iso e).inv_hom_id

example (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (n : ℤ) :
    HomotopyCategory.homMk (integerValue e n) = 𝟙 (HomotopyCategory.mk a) := by
  change HomotopyCategory.homMk (integerValue e n) = HomotopyCategory.homMk (𝟙 a)
  exact (HomotopyCategory.homMk_eq_iff _ _).2 ⟨integerTrivialization e T n⟩

end IntegerClassProjection

end CategoryTheory.Bicategory.CoherentLoop.IntegerHomotopyImportIntegrity

end
