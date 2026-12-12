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

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Basic

/-!
# Evaluation of the strict string bicategory

The specified evaluation hom functors assemble into a pseudofunctor from the
strict string bicategory to the original bicategory. Its identity and composition
constraints are the actual free-bicategory evaluation caps.

Both whisker laws and the associator/unitor laws retain these chosen caps and
all original two-cells. No inverse pseudofunctor or coherence law is assumed.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver
open scoped CategoryTheory.Prod

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The left whisker constraint is the genuine evaluation naturality square,
with the target concatenation cap cancelled by its actual inverse. -/
theorem evaluation_whisker_left (a b c : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :
    (evaluationFunctor a c).map ((concatWhiskerLeftFunctor a b c p).map η) =
      (pathEvalConcatIso p q).hom ≫
        pathEval p ◁ (evaluationFunctor b c).map η ≫
        (pathEvalConcatIso p q').inv := by
  have h := concatEvaluationIso_naturality a b c (𝟙 p) η
  change
    (evaluationFunctor a c).map ((concatWhiskerLeftFunctor a b c p).map η) ≫
        (pathEvalConcatIso p q').hom =
      (pathEvalConcatIso p q).hom ≫
        ((𝟙 (pathEval p) ▷ pathEval q) ≫
          (pathEval p ◁ (evaluationFunctor b c).map η)) at h
  simp only [Bicategory.id_whiskerRight, Category.id_comp] at h
  have hCancel :
      (evaluationFunctor a c).map ((concatWhiskerLeftFunctor a b c p).map η) =
        ((pathEvalConcatIso p q).hom ≫
          pathEval p ◁ (evaluationFunctor b c).map η) ≫
          (pathEvalConcatIso p q').inv :=
    (Iso.eq_comp_inv (pathEvalConcatIso p q')).2 h
  exact hCancel.trans
    ((instB.homCategory a c).assoc
      (pathEvalConcatIso p q).hom
      (pathEval p ◁ (evaluationFunctor b c).map η)
      (pathEvalConcatIso p q').inv)

/-- The right whisker constraint uses the same actual evaluation natural
isomorphism at an identity in its second factor. -/
theorem evaluation_whisker_right (a b c : B)
    {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :
    (evaluationFunctor a c).map ((concatWhiskerRightFunctor a b c q).map η) =
      (pathEvalConcatIso p q).hom ≫
        (evaluationFunctor a b).map η ▷ pathEval q ≫
        (pathEvalConcatIso p' q).inv := by
  have h := concatEvaluationIso_naturality a b c η (𝟙 q)
  change
    (evaluationFunctor a c).map ((concatWhiskerRightFunctor a b c q).map η) ≫
        (pathEvalConcatIso p' q).hom =
      (pathEvalConcatIso p q).hom ≫
        (((evaluationFunctor a b).map η ▷ pathEval q) ≫
          (pathEval p' ◁ 𝟙 (pathEval q))) at h
  simp only [Bicategory.whiskerLeft_id] at h
  have hNormalized :
      (evaluationFunctor a c).map ((concatWhiskerRightFunctor a b c q).map η) ≫
          (pathEvalConcatIso p' q).hom =
        (pathEvalConcatIso p q).hom ≫
          ((evaluationFunctor a b).map η ▷ pathEval q) :=
    h.trans
      (((instB.homCategory a c).assoc
        (pathEvalConcatIso p q).hom
        ((evaluationFunctor a b).map η ▷ pathEval q)
        (𝟙 (pathEval p' ≫ pathEval q))).symm.trans
        ((instB.homCategory a c).comp_id
          ((pathEvalConcatIso p q).hom ≫
            ((evaluationFunctor a b).map η ▷ pathEval q))))
  have hCancel :
      (evaluationFunctor a c).map ((concatWhiskerRightFunctor a b c q).map η) =
        ((pathEvalConcatIso p q).hom ≫
          (evaluationFunctor a b).map η ▷ pathEval q) ≫
          (pathEvalConcatIso p' q).inv :=
    (Iso.eq_comp_inv (pathEvalConcatIso p' q)).2 hNormalized
  exact hCancel.trans
    ((instB.homCategory a c).assoc
      (pathEvalConcatIso p q).hom
      ((evaluationFunctor a b).map η ▷ pathEval q)
      (pathEvalConcatIso p' q).inv)

/-- The actual equality-component associator maps to the native structural
cap equation, retaining the mapped string-associativity cell. -/
theorem evaluation_associator (a b c d : B)
    (p : HomCategory a b) (q : HomCategory b c) (r : HomCategory c d) :
    (evaluationFunctor a d).map
        (((concatAssociatorNatIso a b c d).app (p, (q, r))).hom) =
      (pathEvalConcatIso (p.comp q) r).hom ≫
        (pathEvalConcatIso p q).hom ▷ pathEval r ≫
        (α_ (pathEval p) (pathEval q) (pathEval r)).hom ≫
        pathEval p ◁ (pathEvalConcatIso q r).inv ≫
        (pathEvalConcatIso p (q.comp r)).inv := by
  rw [concatAssociatorNatIso_app]
  let E0 : LocallyDiscrete (Paths B) ⥤ᵖ B := @structuralPathEvaluation B instB
  let p0 :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  let q0 :
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (c : Paths B) := ⟨q⟩
  let r0 :
      LocallyDiscrete.mk (C := Paths B) (c : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (d : Paths B) := ⟨r⟩
  have hIso := @mappedPathAssociator B instB a b c d p q r
  have h := congrArg
    (fun e : pathEval ((p.comp q).comp r) ≅ pathEval (p.comp (q.comp r)) => e.hom)
    hIso
  change
    (evaluationFunctor a d).map
        (eqToHom (C := HomCategory a d) (Path.comp_assoc p q r)) =
      E0.map₂ (α_ p0 q0 r0).hom at h
  exact h.trans (@pathEvalConcatIso_associator B instB a b c d p q r)

/-- The actual left unitor maps to the native left-unitor cap equation, with
the chosen structural identity cap rather than a replacement reflexive cap. -/
theorem evaluation_left_unitor (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map (((concatLeftUnitorNatIso a b).app p).hom) =
      (pathEvalConcatIso (Path.nil : Path a a) p).hom ≫
        (structuralPathMapId a).hom ▷ pathEval p ≫
        (λ_ (pathEval p)).hom := by
  rw [concatLeftUnitorNatIso_app]
  let E0 : LocallyDiscrete (Paths B) ⥤ᵖ B := @structuralPathEvaluation B instB
  let p0 :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  have hIso := @mappedPathLeftUnitor B instB a b p
  have h := congrArg
    (fun e : pathEval ((Path.nil : Path a a).comp p) ≅ pathEval p => e.hom)
    hIso
  change
    (evaluationFunctor a b).map
        (eqToHom (C := HomCategory a b) (Path.nil_comp p)) =
      E0.map₂ (λ_ p0).hom at h
  exact h.trans (@pathEvalConcatIso_left_unitor B instB a b p)

/-- The actual right unitor maps to the native right-unitor cap equation with
the same chosen structural identity cap. -/
theorem evaluation_right_unitor (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map (((concatRightUnitorNatIso a b).app p).hom) =
      (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫
        pathEval p ◁ (structuralPathMapId b).hom ≫
        (ρ_ (pathEval p)).hom := by
  rw [concatRightUnitorNatIso_app]
  let E0 : LocallyDiscrete (Paths B) ⥤ᵖ B := @structuralPathEvaluation B instB
  let p0 :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  have hIso := @mappedPathRightUnitor B instB a b p
  have h := congrArg
    (fun e : pathEval (p.comp (Path.nil : Path b b)) ≅ pathEval p => e.hom)
    hIso
  change
    (evaluationFunctor a b).map
        (eqToHom (C := HomCategory a b) (Path.comp_nil p)) =
      E0.map₂ (ρ_ p0).hom at h
  exact h.trans (@pathEvalConcatIso_right_unitor B instB a b p)

/-- Evaluation from the actual string bicategory to the original bicategory.
All original two-cells are retained; the hom action is the specified evaluation
functor, with the actual native structural identity and concatenation caps. -/
def evaluationPseudofunctor :
    @Pseudofunctor (Paths B) (@stringBicategory B instB) B instB := by
  let homFunctors (a b : Paths B) :=
    @evaluationFunctor B instB (a : B) (b : B)
  let identityCaps (a : B) := @structuralPathMapId B instB a
  let compositionCaps (a b c : B)
      (p : HomCategory a b) (q : HomCategory b c) :=
    @pathEvalConcatIso B instB a b c p q
  let leftProofs (a b c : B)
      (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :=
    @evaluation_whisker_left B instB a b c p q q' η
  let rightProofs (a b c : B)
      {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :=
    @evaluation_whisker_right B instB a b c p p' η q
  let associatorProofs (a b c d : B)
      (p : HomCategory a b) (q : HomCategory b c) (r : HomCategory c d) :=
    @evaluation_associator B instB a b c d p q r
  let leftUnitorProofs (a b : B) (p : HomCategory a b) :=
    @evaluation_left_unitor B instB a b p
  let rightUnitorProofs (a b : B) (p : HomCategory a b) :=
    @evaluation_right_unitor B instB a b p
  letI instS : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  let P : @PrelaxFunctor (Paths B) instS B instB :=
    @PrelaxFunctor.mkOfHomFunctors (Paths B) instS B instB
      (fun a : Paths B => (a : B)) homFunctors
  exact {
    toPrelaxFunctor := P
    mapId a := identityCaps (a : B)
    mapComp {a b c} p q := compositionCaps (a : B) (b : B) (c : B) p q
    map₂_whisker_left {a b c} p {q q'} η :=
      leftProofs (a : B) (b : B) (c : B) p η
    map₂_whisker_right {a b c} {p p'} η q :=
      rightProofs (a : B) (b : B) (c : B) η q
    map₂_associator {a b c d} p q r :=
      associatorProofs (a : B) (b : B) (c : B) (d : B) p q r
    map₂_left_unitor {a b} p := leftUnitorProofs (a : B) (b : B) p
    map₂_right_unitor {a b} p := rightUnitorProofs (a : B) (b : B) p
  }

/-- Evaluation is literally the same-object map. -/
@[simp]
theorem evaluationPseudofunctor_obj (a : B) :
    (@evaluationPseudofunctor B instB).obj (a : Paths B) = a :=
  rfl

/-- The one-cell action is the specified left-associated path evaluation. -/
@[simp]
theorem evaluationPseudofunctor_map {a b : B} (p : HomCategory a b) :
    (@evaluationPseudofunctor B instB).map
        (X := (a : Paths B)) (Y := (b : Paths B)) p = pathEval p :=
  rfl

/-- Every original two-cell between evaluations is mapped to itself. -/
@[simp]
theorem evaluationPseudofunctor_map₂ {a b : B}
    {p q : HomCategory a b} (η : p ⟶ q) :
    (@evaluationPseudofunctor B instB).map₂
        (a := (a : Paths B)) (b := (b : Paths B)) η = η.hom :=
  rfl

/-- The complete hom functor is the specified evaluation, not just an
objectwise surrogate for it. -/
theorem evaluationPseudofunctor_mapFunctor (a b : B) :
    @PrelaxFunctor.mapFunctor (Paths B) (@stringBicategory B instB) B instB
        (@Pseudofunctor.toPrelaxFunctor (Paths B) (@stringBicategory B instB) B instB
          (@evaluationPseudofunctor B instB))
        (a : Paths B) (b : Paths B) = @evaluationFunctor B instB a b :=
  rfl

/-- The full chosen identity cap is retained. -/
@[simp]
theorem evaluationPseudofunctor_mapId (a : B) :
    @Pseudofunctor.mapId (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB) (a : Paths B) =
      @structuralPathMapId B instB a :=
  rfl

/-- The full chosen compositor is the actual mapped free comparison cap. -/
@[simp]
theorem evaluationPseudofunctor_mapComp {a b c : B}
    (p : HomCategory a b) (q : HomCategory b c) :
    @Pseudofunctor.mapComp (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB)
        (a : Paths B) (b : Paths B) (c : Paths B) p q =
      @pathEvalConcatIso B instB a b c p q :=
  rfl

/-- The empty path evaluates to the original identity one-cell. -/
@[simp]
theorem evaluationPseudofunctor_map_nil (a : B) :
    (@evaluationPseudofunctor B instB).map
        (X := (a : Paths B)) (Y := (a : Paths B)) (Path.nil : Path a a) = 𝟙 a :=
  rfl

/-- A final arrow is appended on the right of the fixed evaluation. -/
@[simp]
theorem evaluationPseudofunctor_map_cons {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    (@evaluationPseudofunctor B instB).map
        (X := (a : Paths B)) (Y := (c : Paths B)) (p.cons f) = pathEval p ≫ f :=
  rfl

/-- The singleton still evaluates with its initial identity; it is not
silently identified with the original one-cell. -/
@[simp]
theorem evaluationPseudofunctor_map_singleton {a b : B} (f : a ⟶ b) :
    (@evaluationPseudofunctor B instB).map
        (X := (a : Paths B)) (Y := (b : Paths B)) f.toPath = 𝟙 a ≫ f :=
  rfl

/-- The genuine unequal-length empty-to-singleton-identity two-cell is mapped
to the inverse original left unitor at the identity, not to a fabricated zero. -/
theorem evaluationPseudofunctor_empty_identity_image (a : B) :
    (@evaluationPseudofunctor B instB).map₂
        (a := (a : Paths B)) (b := (a : Paths B)) (emptyIdentityIso a).hom =
      (λ_ (𝟙 a)).inv :=
  rfl

end CategoryTheory.Bicategory.StrictificationHom
