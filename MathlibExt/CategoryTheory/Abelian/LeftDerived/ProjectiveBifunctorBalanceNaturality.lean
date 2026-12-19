/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorBalance

/-!
# Naturality of the biadditive projective balance comparison

Actual maps of the two original projective resolutions commute with both
augmentation maps and single-factor charts. Their native computing
isomorphisms use the degree-zero equations obtained from the full
augmentation squares. The two readers of the common total therefore give
a comparison natural in both source variables.

The proof is independent of module categories and all three category
universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u₁ v₁ u₂ v₂ uE vE

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasProjectiveResolutions C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasProjectiveResolutions C₂]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C₁ ⥤ C₂ ⥤ E) [F.Additive] [∀ X : C₁, (F.obj X).Additive]
  [hF : ProjectivePartialExact F]

local notation "CX" => C₁
local notation "CY" => C₂
local notation "CZ" => E
local notation "c" => ComplexShape.down ℕ

private abbrev G : ChainComplex CX ℕ ⥤ ChainComplex CY ℕ ⥤ HomologicalComplex₂ CZ c c :=
  F.mapBifunctorHomologicalComplex c c

variable {X X' : CX} {Y Y' : CY}

private def doubleMap (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) :
    projectiveResolutionBifunctorBicomplex F P Q ⟶
      projectiveResolutionBifunctorBicomplex F P' Q' :=
  ((G F).map p).app Q.complex ≫ ((G F).obj P'.complex).map q

private def rightStageMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') :
    ((G F).obj P.complex).obj ((ChainComplex.single₀ CY).obj Y) ⟶
      ((G F).obj P'.complex).obj ((ChainComplex.single₀ CY).obj Y') :=
  ((G F).map p).app ((ChainComplex.single₀ CY).obj Y) ≫
    ((G F).obj P'.complex).map ((ChainComplex.single₀ CY).map g)

private def leftStageMap (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) :
    ((G F).obj ((ChainComplex.single₀ CX).obj X)).obj Q.complex ⟶
      ((G F).obj ((ChainComplex.single₀ CX).obj X')).obj Q'.complex :=
  ((G F).map ((ChainComplex.single₀ CX).map f)).app Q.complex ≫
    ((G F).obj ((ChainComplex.single₀ CX).obj X')).map q

private def firstModelMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') :
    ((F.flip.obj Y).mapHomologicalComplex c).obj P.complex ⟶
      ((F.flip.obj Y').mapHomologicalComplex c).obj P'.complex :=
  ((F.flip.obj Y).mapHomologicalComplex c).map p ≫
    (NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex

private def secondModelMap (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) :
    ((F.obj X).mapHomologicalComplex c).obj Q.complex ⟶
      ((F.obj X').mapHomologicalComplex c).obj Q'.complex :=
  (NatTrans.mapHomologicalComplex (F.map f) c).app Q.complex ≫
    ((F.obj X').mapHomologicalComplex c).map q

private def firstDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).obj X ⟶ ((F.flip.obj Y').leftDerived n).obj X' :=
  ((F.flip.obj Y).leftDerived n).map f ≫ (NatTrans.leftDerived (F.flip.map g) n).app X'

private def secondDerivedMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.obj X).leftDerived n).obj Y ⟶ ((F.obj X').leftDerived n).obj Y' :=
  (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g

/-- Let F : C₁ ⥤ C₂ ⥤ E be biadditive between abelian categories with
projective resolutions in both sources and projective-input partials
preserving homology. For supplied P,Q,P',Q', chain maps p,q and g : Y → Y'
with q ≫ Q'.π = Q.π ≫ single₀(g), the native double map D(p,q) satisfies
D(p,q) ≫ a_R(P',Q') = a_R(P,Q) ≫ R(p,g). Here a_R is the original
second-resolution augmentation, and R(p,g) is induced by p and single₀(g)
on its target. No augmentation-lift equation for p is required. -/
theorem projectiveResolutionBifunctorRightAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) :
    doubleMap F P Q P' Q' p q ≫ projectiveResolutionBifunctorRightAugmentation F P' Q' =
      projectiveResolutionBifunctorRightAugmentation F P Q ≫ rightStageMap F P P' p g := by
  dsimp only [doubleMap, rightStageMap, projectiveResolutionBifunctorRightAugmentation]
  calc
    (((G F).map p).app Q.complex ≫ ((G F).obj P'.complex).map q) ≫
        ((G F).obj P'.complex).map Q'.π =
      ((G F).map p).app Q.complex ≫ ((G F).obj P'.complex).map (q ≫ Q'.π) := by
        rw [Functor.map_comp, Category.assoc]
    _ = ((G F).map p).app Q.complex ≫
        ((G F).obj P'.complex).map (Q.π ≫ (ChainComplex.single₀ CY).map g) := by rw [hq]
    _ = ((G F).obj P.complex).map Q.π ≫
        ((G F).map p).app ((ChainComplex.single₀ CY).obj Y) ≫
          ((G F).obj P'.complex).map ((ChainComplex.single₀ CY).map g) := by
      rw [Functor.map_comp, ← NatTrans.naturality_assoc]

/-- Let F : C₁ ⥤ C₂ ⥤ E be biadditive between abelian categories with
projective resolutions in both sources and projective-input partials
preserving homology. For supplied P,Q,P',Q', chain maps p,q and f : X → X'
with p ≫ P'.π = P.π ≫ single₀(f), the native double map D(p,q) satisfies
D(p,q) ≫ a_L(P',Q') = a_L(P,Q) ≫ L(f,q). Here a_L is the original
first-resolution augmentation, and L(f,q) is induced by single₀(f) and q
on its target. No augmentation-lift equation for q is required. -/
theorem projectiveResolutionBifunctorLeftAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) :
    doubleMap F P Q P' Q' p q ≫ projectiveResolutionBifunctorLeftAugmentation F P' Q' =
      projectiveResolutionBifunctorLeftAugmentation F P Q ≫ leftStageMap F Q Q' f q := by
  dsimp only [doubleMap, leftStageMap, projectiveResolutionBifunctorLeftAugmentation]
  calc
    (((G F).map p).app Q.complex ≫ ((G F).obj P'.complex).map q) ≫
        ((G F).map P'.π).app Q'.complex =
      ((G F).map p).app Q.complex ≫ ((G F).map P'.π).app Q.complex ≫
        ((G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
          rw [Category.assoc, NatTrans.naturality]
    _ = ((G F).map (p ≫ P'.π)).app Q.complex ≫
        ((G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    _ = ((G F).map (P.π ≫ (ChainComplex.single₀ CX).map f)).app Q.complex ≫
        ((G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by rw [hp]
    _ = ((G F).map P.π).app Q.complex ≫
        ((G F).map ((ChainComplex.single₀ CX).map f)).app Q.complex ≫
          ((G F).obj ((ChainComplex.single₀ CX).obj X')).map q := by
      rw [Functor.map_comp, NatTrans.comp_app]

private def doubleTotalMap (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) :
    projectiveResolutionBifunctorTotal F P Q ⟶ projectiveResolutionBifunctorTotal F P' Q' :=
  HomologicalComplex₂.total.map (doubleMap F P Q P' Q' p q) c

private def rightTotalMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') :
    projectiveResolutionBifunctorRightTotal F P Q ⟶ projectiveResolutionBifunctorRightTotal F P' Q' :=
  HomologicalComplex₂.total.map (rightStageMap F P P' p g) c

private def leftTotalMap (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) :
    projectiveResolutionBifunctorLeftTotal F P Q ⟶ projectiveResolutionBifunctorLeftTotal F P' Q' :=
  HomologicalComplex₂.total.map (leftStageMap F Q Q' f q) c

/-- Let F be biadditive between abelian categories with projective
resolutions in both sources and projective-input partials preserving
homology. For maps p : P → P', q : Q → Q' and g : Y → Y' satisfying
q ≫ Q'.π = Q.π ≫ single₀(g), the induced native total maps satisfy
Tot(D(p,q)) ≫ A_R(P',Q') = A_R(P,Q) ≫ Tot(R(p,g)). Here A_R is the
original second-resolution total augmentation, with the down-ℕ total
shape and its native differential signs unchanged. -/
theorem projectiveResolutionBifunctorRightTotalAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) :
    doubleTotalMap F P Q P' Q' p q ≫
        projectiveResolutionBifunctorRightTotalAugmentation F P' Q' =
      projectiveResolutionBifunctorRightTotalAugmentation F P Q ≫ rightTotalMap F P P' Q Q' p g := by
  simpa only [Functor.map_comp] using
    (HomologicalComplex₂.totalFunctor CZ c c c).congr_map
      (projectiveResolutionBifunctorRightAugmentation_naturality F P Q P' Q' p q g hq)

/-- Let F be biadditive between abelian categories with projective
resolutions in both sources and projective-input partials preserving
homology. For maps p : P → P', q : Q → Q' and f : X → X' satisfying
p ≫ P'.π = P.π ≫ single₀(f), the native total maps satisfy
Tot(D(p,q)) ≫ A_L(P',Q') = A_L(P,Q) ≫ Tot(L(f,q)). The original
first-resolution augmentation A_L is transported by the genuine signed
total flip and equals its native total map; these signs are retained. -/
theorem projectiveResolutionBifunctorLeftTotalAugmentation_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) :
    doubleTotalMap F P Q P' Q' p q ≫
        projectiveResolutionBifunctorLeftTotalAugmentation F P' Q' =
      projectiveResolutionBifunctorLeftTotalAugmentation F P Q ≫ leftTotalMap F P P' Q Q' f q := by
  rw [projectiveResolutionBifunctorLeftTotalAugmentation_eq_native,
    projectiveResolutionBifunctorLeftTotalAugmentation_eq_native]
  simpa only [Functor.map_comp] using
    (HomologicalComplex₂.totalFunctor CZ c c c).congr_map
      (projectiveResolutionBifunctorLeftAugmentation_naturality F P Q P' Q' p q f hp)

private theorem rightStageMap_cell
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') (n : ℕ) :
    ((rightStageMap F P P' p g).f n).f 0 = (firstModelMap F P P' p g).f n := by
  change (F.map (p.f n)).app Y ≫ (F.obj (P'.complex.X n)).map
    (((ChainComplex.single₀ CY).map g).f 0) = _
  rw [ChainComplex.single₀_map_f_zero]
  rfl

private theorem leftStageMap_cell
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) (n : ℕ) :
    ((leftStageMap F Q Q' f q).f 0).f n = (secondModelMap F Q Q' f q).f n := by
  change (F.map (((ChainComplex.single₀ CX).map f).f 0)).app (Q.complex.X n) ≫
    (F.obj X').map (q.f n) = _
  rw [ChainComplex.single₀_map_f_zero]
  rfl

private theorem rightChart_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') :
    firstModelMap F P P' p g ≫ (projectiveResolutionBifunctorRightSingleTotalIso F P' Q').hom =
      (projectiveResolutionBifunctorRightSingleTotalIso F P Q).hom ≫
        rightTotalMap F P P' Q Q' p g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,
    projectiveResolutionBifunctorRightSingleTotalIso_hom_f]
  rw [← rightStageMap_cell F P P' p g n]
  exact (HomologicalComplex₂.ιTotal_map _ _ (rightStageMap F P P' p g)
    c n 0 n (Nat.add_zero n)).symm

private theorem leftChart_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) :
    secondModelMap F Q Q' f q ≫ (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q').hom =
      (projectiveResolutionBifunctorLeftSingleTotalIso F P Q).hom ≫
        leftTotalMap F P P' Q Q' f q := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,
    projectiveResolutionBifunctorLeftSingleTotalIso_hom_f]
  rw [← leftStageMap_cell F Q Q' f q n]
  exact (HomologicalComplex₂.ιTotal_map _ _ (leftStageMap F Q Q' f q)
    c 0 n n (Nat.zero_add n)).symm

@[reassoc]
private theorem rightChart_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (g : Y ⟶ Y') (n : ℕ) :
    HomologicalComplex.homologyMap (firstModelMap F P P' p g) n ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorRightSingleTotalIso F P' Q') n).hom =
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorRightSingleTotalIso F P Q) n).hom ≫
          HomologicalComplex.homologyMap (rightTotalMap F P P' Q Q' p g) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (rightChart_square F P Q P' Q' p g)

@[reassoc]
private theorem leftChart_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (q : Q.complex ⟶ Q'.complex) (n : ℕ) :
    HomologicalComplex.homologyMap (secondModelMap F Q Q' f q) n ≫
        (HomologicalComplex.homologyMapIso
          (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q') n).hom =
      (HomologicalComplex.homologyMapIso
        (projectiveResolutionBifunctorLeftSingleTotalIso F P Q) n).hom ≫
          HomologicalComplex.homologyMap (leftTotalMap F P P' Q Q' f q) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (leftChart_square F P Q P' Q' f q)

@[reassoc]
private theorem rightAugmentation_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (g : Y ⟶ Y')
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (doubleTotalMap F P Q P' Q' p q) n ≫
        HomologicalComplex.homologyMap
          (projectiveResolutionBifunctorRightTotalAugmentation F P' Q') n =
      HomologicalComplex.homologyMap (projectiveResolutionBifunctorRightTotalAugmentation F P Q) n ≫
        HomologicalComplex.homologyMap (rightTotalMap F P P' Q Q' p g) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (projectiveResolutionBifunctorRightTotalAugmentation_naturality F P Q P' Q' p q g hq)

@[reassoc]
private theorem leftAugmentation_homology_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex) (f : X ⟶ X')
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) (n : ℕ) :
    HomologicalComplex.homologyMap (doubleTotalMap F P Q P' Q' p q) n ≫
        HomologicalComplex.homologyMap
          (projectiveResolutionBifunctorLeftTotalAugmentation F P' Q') n =
      HomologicalComplex.homologyMap (projectiveResolutionBifunctorLeftTotalAugmentation F P Q) n ≫
        HomologicalComplex.homologyMap (leftTotalMap F P P' Q Q' f q) n := by
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f n)
      (projectiveResolutionBifunctorLeftTotalAugmentation_naturality F P Q P' Q' p q f hp)

private theorem coefficient_computing_square
    {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
    [HasProjectiveResolutions A] (F₀ F₁ : A ⥤ D) [F₀.Additive] [F₁.Additive]
    (α : F₀ ⟶ F₁) {Z : A} (P : ProjectiveResolution Z) (n : ℕ) :
    (NatTrans.leftDerived α n).app Z ≫ (P.isoLeftDerivedObj F₁ n).hom =
      (P.isoLeftDerivedObj F₀ n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α c).app P.complex) n := by
  rw [ProjectiveResolution.leftDerived_app_eq α P n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem firstComputing_square
    (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (f : X ⟶ X') (g : Y ⟶ Y') (p : P.complex ⟶ P'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f) (n : ℕ) :
    firstDerivedMap F f g n ≫ (P'.isoLeftDerivedObj (F.flip.obj Y') n).hom =
      (P.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
        HomologicalComplex.homologyMap (firstModelMap F P P' p g) n := by
  have hp0 : p.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f := by
    have h := congrArg (fun k => k.f 0) hp
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h
  dsimp only [firstDerivedMap]
  calc
    (((F.flip.obj Y).leftDerived n).map f ≫
        (NatTrans.leftDerived (F.flip.map g) n).app X') ≫
          (P'.isoLeftDerivedObj (F.flip.obj Y') n).hom =
      ((F.flip.obj Y).leftDerived n).map f ≫
        (P'.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
          HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex) n := by
      rw [Category.assoc, coefficient_computing_square]
    _ = (P.isoLeftDerivedObj (F.flip.obj Y) n).hom ≫
        HomologicalComplex.homologyMap
          (((F.flip.obj Y).mapHomologicalComplex c).map p) n ≫
            HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex (F.flip.map g) c).app P'.complex) n := by
      rw [← Category.assoc,
        ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P P' p hp0
          (F.flip.obj Y) n, Category.assoc]
    _ = _ := by rw [firstModelMap, HomologicalComplex.homologyMap_comp]

@[reassoc]
private theorem secondComputing_square
    (Q : ProjectiveResolution Y) (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (q : Q.complex ⟶ Q'.complex)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    secondDerivedMap F f g n ≫ (Q'.isoLeftDerivedObj (F.obj X') n).hom =
      (Q.isoLeftDerivedObj (F.obj X) n).hom ≫
        HomologicalComplex.homologyMap (secondModelMap F Q Q' f q) n := by
  have hq0 : q.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ g := by
    have h := congrArg (fun k => k.f 0) hq
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using h
  dsimp only [secondDerivedMap]
  calc
    ((NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g) ≫
        (Q'.isoLeftDerivedObj (F.obj X') n).hom =
      (NatTrans.leftDerived (F.map f) n).app Y ≫
        (Q.isoLeftDerivedObj (F.obj X') n).hom ≫
          HomologicalComplex.homologyMap (((F.obj X').mapHomologicalComplex c).map q) n := by
      rw [Category.assoc,
        ProjectiveResolution.isoLeftDerivedObj_hom_naturality g Q Q' q hq0 (F.obj X') n]
    _ = (Q.isoLeftDerivedObj (F.obj X) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (F.map f) c).app Q.complex) n ≫
            HomologicalComplex.homologyMap (((F.obj X').mapHomologicalComplex c).map q) n := by
      rw [← Category.assoc, coefficient_computing_square, Category.assoc]
    _ = _ := by rw [secondModelMap, HomologicalComplex.homologyMap_comp]

@[reassoc]
private theorem firstReader_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (doubleTotalMap F P Q P' Q' p q) n ≫
        (projectiveBifunctorFirstDerivedReader F P' Q' n).hom =
      (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫ firstDerivedMap F f g n := by
  apply (cancel_mono ((P'.isoLeftDerivedObj (F.flip.obj Y') n).hom ≫
    (HomologicalComplex.homologyMapIso
      (projectiveResolutionBifunctorRightSingleTotalIso F P' Q') n).hom)).1
  dsimp only [projectiveBifunctorFirstDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [firstComputing_square_assoc F P P' f g p hp n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [rightChart_homology_square F P Q P' Q' p g n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact rightAugmentation_homology_square F P Q P' Q' p q g hq n

@[reassoc]
private theorem secondReader_square
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    HomologicalComplex.homologyMap (doubleTotalMap F P Q P' Q' p q) n ≫
        (projectiveBifunctorSecondDerivedReader F P' Q' n).hom =
      (projectiveBifunctorSecondDerivedReader F P Q n).hom ≫ secondDerivedMap F f g n := by
  apply (cancel_mono ((Q'.isoLeftDerivedObj (F.obj X') n).hom ≫
    (HomologicalComplex.homologyMapIso
      (projectiveResolutionBifunctorLeftSingleTotalIso F P' Q') n).hom)).1
  dsimp only [projectiveBifunctorSecondDerivedReader, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [secondComputing_square_assoc F Q Q' f g q hq n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [leftChart_homology_square F P Q P' Q' f q n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact leftAugmentation_homology_square F P Q P' Q' p q f hp n

/-- The balanced comparison is natural in both source arguments for their actual resolution lifts. -/
@[reassoc]
theorem projectiveBifunctorLeftDerivedBalanceIso_naturality
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (P' : ProjectiveResolution X') (Q' : ProjectiveResolution Y')
    (f : X ⟶ X') (g : Y ⟶ Y')
    (p : P.complex ⟶ P'.complex) (q : Q.complex ⟶ Q'.complex)
    (hp : p ≫ P'.π = P.π ≫ (ChainComplex.single₀ CX).map f)
    (hq : q ≫ Q'.π = Q.π ≫ (ChainComplex.single₀ CY).map g) (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).map f ≫
        (NatTrans.leftDerived (F.flip.map g) n).app X' ≫
          (projectiveBifunctorLeftDerivedBalanceIso F P' Q' n).hom =
      (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom ≫
        (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g := by
  change firstDerivedMap F f g n ≫ (projectiveBifunctorLeftDerivedBalanceIso F P' Q' n).hom =
    (projectiveBifunctorLeftDerivedBalanceIso F P Q n).hom ≫ secondDerivedMap F f g n
  apply (cancel_epi (projectiveBifunctorFirstDerivedReader F P Q n).hom).1
  simp only [Category.assoc]
  rw [← firstReader_square_assoc F P Q P' Q' f g p q hp hq n,
    projectiveBifunctorLeftDerivedBalanceIso_reader,
    projectiveBifunctorLeftDerivedBalanceIso_reader_assoc]
  exact secondReader_square F P Q P' Q' f g p q hp hq n

include hF in
/-- The same-order balance comparison using the native selected resolutions. -/
def leftDerivedBalanceObjectIso (X : C₁) (Y : C₂) (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).obj X ≅ ((F.obj X).leftDerived n).obj Y :=
  projectiveBifunctorLeftDerivedBalanceIso F (projectiveResolution X) (projectiveResolution Y) n

/-- The selected-resolution comparison is natural in both original variables. -/
@[reassoc]
theorem leftDerivedBalanceObjectIso_naturality
    {X X' : C₁} {Y Y' : C₂} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    ((F.flip.obj Y).leftDerived n).map f ≫
      (NatTrans.leftDerived (F.flip.map g) n).app X' ≫
        (leftDerivedBalanceObjectIso F X' Y' n).hom =
          (leftDerivedBalanceObjectIso F X Y n).hom ≫
            (NatTrans.leftDerived (F.map f) n).app Y ≫ ((F.obj X').leftDerived n).map g := by
  exact projectiveBifunctorLeftDerivedBalanceIso_naturality F
    (projectiveResolution X) (projectiveResolution Y)
    (projectiveResolution X') (projectiveResolution Y') f g
    (ProjectiveResolution.lift f _ _) (ProjectiveResolution.lift g _ _)
    (ProjectiveResolution.lift_commutes f _ _) (ProjectiveResolution.lift_commutes g _ _) n

/-- Every pair of original projective resolutions computes the same natural comparison. -/
theorem leftDerivedBalanceObjectIso_eq_of_resolutions
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    leftDerivedBalanceObjectIso F X Y n = projectiveBifunctorLeftDerivedBalanceIso F P Q n := by
  apply Iso.ext
  have h := projectiveBifunctorLeftDerivedBalanceIso_naturality F P Q
    (projectiveResolution X) (projectiveResolution Y) (𝟙 X) (𝟙 Y)
    (ProjectiveResolution.lift (𝟙 X) P _) (ProjectiveResolution.lift (𝟙 Y) Q _)
    (ProjectiveResolution.lift_commutes (𝟙 X) P _)
    (ProjectiveResolution.lift_commutes (𝟙 Y) Q _) n
  simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id, leftDerivedBalanceObjectIso] using h

include hF in
/-- For a biadditive functor whose projective-input partial functors preserve
homology, left derivation in the first and second variables is naturally
isomorphic in the same order. The input contains no balance isomorphism. -/
def leftDerivedBalanceIso (n : ℕ) :
    F.leftDerivedBifunctor n ≅ (F.flip.leftDerivedBifunctor n).flip :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun Y => leftDerivedBalanceObjectIso F X Y n) (by
      intro Y Y' g
      simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
        Category.id_comp] using leftDerivedBalanceObjectIso_naturality F (𝟙 X) g n)) (by
      intro X X' f
      apply NatTrans.ext
      funext Y
      simp only [NatTrans.comp_app]
      simpa only [Functor.map_id, NatTrans.leftDerived_id, NatTrans.id_app,
        Category.id_comp, Category.comp_id] using
          leftDerivedBalanceObjectIso_naturality F f (𝟙 Y) n)

/-- Let F be biadditive between abelian categories with native projective
resolutions in both sources, and assume its partial functors at
projective inputs preserve homology. For X∈C₁, Y∈C₂ and n∈ℕ, evaluating
the natural first/second left-derived balance at X and then Y gives
exactly leftDerivedBalanceObjectIso F X Y n. The two source variables
remain in their original order. -/
@[simp]
theorem leftDerivedBalanceIso_app_app (X : C₁) (Y : C₂) (n : ℕ) :
    ((leftDerivedBalanceIso F n).app X).app Y = leftDerivedBalanceObjectIso F X Y n := rfl

/-- The natural comparison retains the characteristic equation on the
common total of any supplied pair of projective resolutions. -/
@[reassoc]
theorem leftDerivedBalanceIso_reader
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    (projectiveBifunctorFirstDerivedReader F P Q n).hom ≫
      (((leftDerivedBalanceIso F n).app X).app Y).hom =
        (projectiveBifunctorSecondDerivedReader F P Q n).hom := by
  rw [leftDerivedBalanceIso_app_app, leftDerivedBalanceObjectIso_eq_of_resolutions]
  exact projectiveBifunctorLeftDerivedBalanceIso_reader F P Q n

end CategoryTheory.Functor
