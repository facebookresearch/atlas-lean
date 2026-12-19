/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.LocalPathComparison

/-!
# Literal clients of right-biased local path evaluation

The generating arrows below are the actual arrows of an arbitrary bicategory. The label
prefunctor is the identity on those objects and arrows. No strictness or local thinness is
assumed of the target. Nonempty values retain every original arrow and their right association;
a prescribed empty arrow is supplied together with its actual isomorphism to the identity.
-/

noncomputable section

namespace CategoryTheory.Bicategory.PrescribedPathEvaluation.OrdinaryLocalPathClient

open CategoryTheory Category Bicategory Quiver

universe uB vB wB uHom vHom

/-- Reverse the entire four-isomorphism comparison word in one fixed hom category. -/
private theorem completeComparison_inverseWord {C : Type uHom} [Category.{vHom} C]
    {x y z t r : C} (sourceComparison : x ≅ y) (structuralComparison : x ≅ z)
    (leftComparison : z ≅ t) (rightComparison : t ≅ r) :
    (sourceComparison.symm ≪≫ structuralComparison ≪≫ leftComparison ≪≫ rightComparison).inv =
      rightComparison.inv ≫ leftComparison.inv ≫ structuralComparison.inv ≫
        sourceComparison.hom := by
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

variable {B : Type uB} [hB : Bicategory.{wB, vB} B]

/-- Use the producer's exact complete free-source hom-category dictionary. -/
local instance nativeFormalHomCategory (a c : B) :
    Category ((@FormalHom B hB.toQuiver) a c) :=
  @FreeBicategory.homCategory B hB.toQuiver (formalObj (Q := B) a) (formalObj (Q := B) c)

/-- Label the generating quiver by its same actual objects and arrows. -/
def label : @Prefunctor B hB.toQuiver B hB.toQuiver where
  obj a := a
  map f := f

/-- Evaluate actual native arrows with an ordinary identity at the empty path. -/
def ordinary :
    @Pseudofunctor (LocallyDiscrete (Paths B)) (@pathBicategory B hB.toQuiver) B hB :=
  normalizedPseudofunctor (label (B := B))

example (a : B) : (ordinary (B := B)).obj (locObj (Q := B) a) = a := rfl

example (a : B) :
    (ordinary (B := B)).map (toLoc (Q := B) (Path.nil : (@Quiver.Path B hB.toQuiver) a a)) =
      𝟙 a := by
  change evaluate (label (B := B)) Path.nil = 𝟙 a
  exact evaluate_nil (label (B := B)) a

example {a b : B} (f : a ⟶ b) :
    (ordinary (B := B)).map (toLoc (Q := B) f.toPath) = f := by
  change evaluate (label (B := B)) f.toPath = f
  exact evaluate_toPath (label (B := B)) f

example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (ordinary (B := B)).map (toLoc (Q := B) (f.toPath.cons g)) = f ≫ g := by
  change evaluate (label (B := B)) (f.toPath.cons g) = f ≫ g
  exact evaluate_pair (label (B := B)) f g

example {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (ordinary (B := B)).map (toLoc (Q := B) ((f.toPath.cons g).cons h)) =
      f ≫ (g ≫ h) := by
  change evaluate (label (B := B)) ((f.toPath.cons g).cons h) = f ≫ (g ≫ h)
  simp only [evaluate_cons, evaluateAux_cons, Quiver.Hom.toPath, evaluateAux_nil, label]

example (a : B) :
    (ordinary (B := B)).mapId (locObj (Q := B) a) = Iso.refl (𝟙 a) :=
  normalizedPseudofunctor_mapId (label (B := B)) a

example {a b c : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) :
    (structuralEvaluation (label (B := B))).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q) =
      liftIso (label (B := B)) (formalConcatComparison (Q := B) p q) :=
  structuralEvaluation_mapComp (label (B := B)) p q

example {a b c : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) :
    ((structuralEvaluation (label (B := B))).mapComp
      (toLoc (Q := B) p) (toLoc (Q := B) q)).inv =
      liftCell (label (B := B)) (formalConcatComparison (Q := B) p q).inv := by
  rw [structuralEvaluation_mapComp, liftIso_inv]

example {a b c : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) :
    (ordinary (B := B)).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q) =
      (eqToIso (structuralEvaluation_map (label (B := B)) (p.comp q))).symm ≪≫
        (structuralEvaluation (label (B := B))).mapComp
          (toLoc (Q := B) p) (toLoc (Q := B) q) ≪≫
        whiskerRightIso (eqToIso (structuralEvaluation_map (label (B := B)) p))
          ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) q)) ≪≫
        whiskerLeftIso (evaluate (label (B := B)) p)
          (eqToIso (structuralEvaluation_map (label (B := B)) q)) := rfl

example {a b c : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) :
    ((ordinary (B := B)).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q)).inv =
      (whiskerLeftIso (evaluate (label (B := B)) p)
        (eqToIso (structuralEvaluation_map (label (B := B)) q))).inv ≫
      (whiskerRightIso (eqToIso (structuralEvaluation_map (label (B := B)) p))
        ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) q))).inv ≫
      ((structuralEvaluation (label (B := B))).mapComp
        (toLoc (Q := B) p) (toLoc (Q := B) q)).inv ≫
      (eqToIso (structuralEvaluation_map (label (B := B)) (p.comp q))).hom := by
  let sourceComparison : @Iso (@Quiver.Hom B hB.toQuiver a c) (hB.homCategory a c)
      ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) (p.comp q)))
      (evaluate (label (B := B)) (p.comp q)) :=
    eqToIso (structuralEvaluation_map (label (B := B)) (p.comp q))
  let structuralComparison : @Iso (@Quiver.Hom B hB.toQuiver a c) (hB.homCategory a c)
      ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) (p.comp q)))
      ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) p) ≫
        (structuralEvaluation (label (B := B))).map (toLoc (Q := B) q)) :=
    (structuralEvaluation (label (B := B))).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q)
  let leftComparison : @Iso (@Quiver.Hom B hB.toQuiver a c) (hB.homCategory a c)
      ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) p) ≫
        (structuralEvaluation (label (B := B))).map (toLoc (Q := B) q))
      (evaluate (label (B := B)) p ≫
        (structuralEvaluation (label (B := B))).map (toLoc (Q := B) q)) :=
    whiskerRightIso (eqToIso (structuralEvaluation_map (label (B := B)) p))
      ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) q))
  let rightComparison : @Iso (@Quiver.Hom B hB.toQuiver a c) (hB.homCategory a c)
      (evaluate (label (B := B)) p ≫
        (structuralEvaluation (label (B := B))).map (toLoc (Q := B) q))
      (evaluate (label (B := B)) p ≫ evaluate (label (B := B)) q) :=
    whiskerLeftIso (evaluate (label (B := B)) p)
      (eqToIso (structuralEvaluation_map (label (B := B)) q))
  have whole : (ordinary (B := B)).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q) =
      sourceComparison.symm ≪≫ structuralComparison ≪≫ leftComparison ≪≫ rightComparison := rfl
  have inverse := congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver a c) (hB.homCategory a c)
      (evaluate (label (B := B)) (p.comp q))
      (evaluate (label (B := B)) p ≫ evaluate (label (B := B)) q) => I.inv) whole
  exact inverse.trans
    (@completeComparison_inverseWord (@Quiver.Hom B hB.toQuiver a c)
      (hB.homCategory a c) _ _ _ _ _ sourceComparison structuralComparison
      leftComparison rightComparison)

section PrescribedEmpty

variable (empty : ∀ a : B, a ⟶ a) (comparison : ∀ a : B, empty a ≅ 𝟙 a)

/-- Change only the empty path value, retaining the supplied entire comparison. -/
def prescribed :
    @Pseudofunctor (LocallyDiscrete (Paths B)) (@pathBicategory B hB.toQuiver) B hB :=
  prescribedPseudofunctor (label (B := B)) empty comparison

example (a : B) :
    (prescribed empty comparison).map (toLoc (Q := B) Path.nil) = empty a := by
  change prescribedValue (label (B := B)) empty (Path.nil : (@Quiver.Path B hB.toQuiver) a a) =
    empty a
  exact prescribedValue_nil (label (B := B)) empty a

example {a b : B} (f : a ⟶ b) :
    (prescribed empty comparison).map (toLoc (Q := B) f.toPath) = f := by
  change prescribedValue (label (B := B)) empty f.toPath = f
  simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil, label]

example {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (prescribed empty comparison).map (toLoc (Q := B) ((f.toPath.cons g).cons h)) =
      f ≫ (g ≫ h) := by
  change prescribedValue (label (B := B)) empty ((f.toPath.cons g).cons h) = f ≫ (g ≫ h)
  simp only [prescribedValue_cons, evaluateAux_cons, Quiver.Hom.toPath, evaluateAux_nil, label]

example (a : B) :
    (prescribed empty comparison).mapId (locObj (Q := B) a) = comparison a :=
  prescribedPseudofunctor_mapId (label (B := B)) empty comparison a

example (a : B) :
    ((prescribed empty comparison).mapId (locObj (Q := B) a)).hom = (comparison a).hom := by
  exact congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver a a) (hB.homCategory a a)
      (empty a) (@CategoryStruct.id B hB.toCategoryStruct a) => I.hom)
    (prescribedPseudofunctor_mapId (label (B := B)) empty comparison a)

example (a : B) :
    ((prescribed empty comparison).mapId (locObj (Q := B) a)).inv = (comparison a).inv := by
  exact congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver a a) (hB.homCategory a a)
      (empty a) (@CategoryStruct.id B hB.toCategoryStruct a) => I.inv)
    (prescribedPseudofunctor_mapId (label (B := B)) empty comparison a)

example {a b c : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) :
    (prescribed empty comparison).mapComp (toLoc (Q := B) p) (toLoc (Q := B) q) =
      (valueComparison (label (B := B)) empty comparison (p.comp q)).symm ≪≫
        (structuralEvaluation (label (B := B))).mapComp
          (toLoc (Q := B) p) (toLoc (Q := B) q) ≪≫
        whiskerRightIso (valueComparison (label (B := B)) empty comparison p)
          ((structuralEvaluation (label (B := B))).map (toLoc (Q := B) q)) ≪≫
        whiskerLeftIso (prescribedValue (label (B := B)) empty p)
          (valueComparison (label (B := B)) empty comparison q) := rfl

example {a b c d : B} (p : (@Quiver.Path B hB.toQuiver) a b)
    (q : (@Quiver.Path B hB.toQuiver) b c) (f : c ⟶ d) :
    (prescribed empty comparison).mapComp (toLoc (Q := B) p) (toLoc (Q := B) (q.cons f)) =
      (by
        change evaluate (label (B := B)) (p.comp (q.cons f)) ≅
          prescribedValue (label (B := B)) empty p ≫ evaluate (label (B := B)) (q.cons f)
        exact eqToIso (evaluate_comp_cons (label (B := B)) p q f) ≪≫
          weakPrefixComparison (label (B := B)) empty comparison p
            (evaluate (label (B := B)) (q.cons f))) :=
  prescribedPseudofunctor_mapComp_cons (label (B := B)) empty comparison p q f

end PrescribedEmpty

end CategoryTheory.Bicategory.PrescribedPathEvaluation.OrdinaryLocalPathClient

end
