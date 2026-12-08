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

public import Mathlib.CategoryTheory.Bicategory.Coherence
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.HorizontalComposition

/-!
# The strict bicategory of strings

For an arbitrary bicategory, finite strings of composable one-cells form a strict
bicategory with the same objects. Its hom-categories retain every original two-cell
between the chosen evaluations, including cells between strings of different lengths.

Evaluation is left-associated with an initial identity. The specified ordinary
hom equivalences use evaluation and singleton functors, with the original left
unitors as their comparison isomorphisms. Concatenation is transported along
actual free-bicategory comparison caps; its chosen associators and unitors are
induced by the corresponding equalities of strings.

The construction uses Mathlib's free bicategory and path APIs. It follows the
project's explicit string factorization of the lower-dimensional strictification
input in Nick Gurski, *An algebraic theory of tricategories*, §6.1.
The bicategory and its strictness proof are explicit values, not global instances.
Evaluation/singleton pseudofunctors and their biequivalence criteria are supplied
in the subsequent modules; biadjoint and Gray strictification coherence is separate.
-/

@[expose] public section

open scoped CategoryTheory.Prod


namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- Left-associated native path evaluation, retaining the initial identity. -/
def pathEval {a b : B} (p : Path a b) : a ⟶ b :=
  FreeBicategory.liftHom (Prefunctor.id B)
    (FreeBicategory.inclusionPathAux p)

@[simp]
theorem pathEval_nil (a : B) : pathEval (Path.nil : Path a a) = 𝟙 a :=
  rfl

@[simp]
theorem pathEval_cons {a b c : B} (p : Path a b) (f : b ⟶ c) :
    pathEval (p.cons f) = pathEval p ≫ f :=
  rfl

@[simp]
theorem pathEval_singleton {a b : B} (f : a ⟶ b) :
    pathEval f.toPath = 𝟙 a ≫ f :=
  rfl

/-- Native words with all original 2-cells between their evaluations.
The object universe is `max u v`, independently of the morphism universe `w`. -/
abbrev HomCategory (a b : B) : Type (max u v) :=
  InducedCategory (a ⟶ b) (pathEval (B := B) (a := a) (b := b))

/-- The specified evaluation functor, forgetting only the word presentation. -/
def evaluationFunctor (a b : B) : HomCategory a b ⥤ (a ⟶ b) :=
  inducedFunctor (pathEval (B := B) (a := a) (b := b))

@[simp]
theorem evaluationFunctor_obj (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).obj p = pathEval p :=
  rfl

@[simp]
theorem evaluationFunctor_map (a b : B) {p q : HomCategory a b} (η : p ⟶ q) :
    (evaluationFunctor a b).map η = η.hom :=
  rfl

/-- The specified singleton functor. Its 2-cell map retains the initial
identity whisker, because a singleton evaluates to `𝟙 a ≫ f`, not to `f`. -/
def singletonFunctor (a b : B) : (a ⟶ b) ⥤ HomCategory a b where
  obj f := f.toPath
  map η := InducedCategory.homMk (𝟙 a ◁ η)
  map_id f := by
    apply InducedCategory.hom_ext
    exact whiskerLeft_id (𝟙 a) f
  map_comp η θ := by
    apply InducedCategory.hom_ext
    exact whiskerLeft_comp (𝟙 a) η θ

@[simp]
theorem singletonFunctor_obj (a b : B) (f : a ⟶ b) :
    (singletonFunctor a b).obj f = f.toPath :=
  rfl

@[simp]
theorem singletonFunctor_map (a b : B) {f g : a ⟶ b} (η : f ⟶ g) :
    (singletonFunctor a b).map η =
      InducedCategory.homMk (D := (a ⟶ b))
        (F := pathEval (B := B) (a := a) (b := b))
        (X := f.toPath) (Y := g.toPath) (𝟙 a ◁ η) :=
  rfl

/-- The chosen unit has the original inverse left-unitor as each underlying
2-cell, with no thinness assumption on the original hom-category. -/
def unitIso (a b : B) :
    𝟭 (HomCategory a b) ≅ evaluationFunctor a b ⋙ singletonFunctor a b :=
  NatIso.ofComponents
    (fun p => InducedCategory.isoMk ((λ_ (pathEval p)).symm))
    (by
      intro p q η
      apply InducedCategory.hom_ext
      change η.hom ≫ (λ_ (pathEval q)).inv =
        (λ_ (pathEval p)).inv ≫ 𝟙 a ◁ η.hom
      exact leftUnitor_inv_naturality η.hom)

/-- The chosen counit is the original left-unitor. -/
def counitIso (a b : B) :
    singletonFunctor a b ⋙ evaluationFunctor a b ≅ 𝟭 (a ⟶ b) :=
  NatIso.ofComponents (fun f => λ_ f) (by
    intro f g η
    change 𝟙 a ◁ η ≫ (λ_ g).hom = (λ_ f).hom ≫ η
    exact leftUnitor_naturality η)

@[simp]
theorem unitIso_hom_app (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map ((unitIso a b).hom.app p) =
      (λ_ (pathEval p)).inv :=
  rfl

@[simp]
theorem unitIso_inv_app (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map ((unitIso a b).inv.app p) =
      (λ_ (pathEval p)).hom :=
  rfl

@[simp]
theorem counitIso_hom_app (a b : B) (f : a ⟶ b) :
    (counitIso a b).hom.app f = (λ_ f).hom :=
  rfl

@[simp]
theorem counitIso_inv_app (a b : B) (f : a ⟶ b) :
    (counitIso a b).inv.app f = (λ_ f).inv :=
  rfl

/-- The specified equivalence, with literal evaluation and singleton functors
and the literal unit and counit above. No choice of an abstract inverse is used. -/
def homEquivalence (a b : B) : HomCategory a b ≌ (a ⟶ b) where
  functor := evaluationFunctor a b
  inverse := singletonFunctor a b
  unitIso := unitIso a b
  counitIso := counitIso a b
  functor_unitIso_comp p := by
    change (λ_ (pathEval p)).inv ≫ (λ_ (pathEval p)).hom = 𝟙 (pathEval p)
    exact (λ_ (pathEval p)).inv_hom_id

@[simp]
theorem homEquivalence_functor (a b : B) :
    (homEquivalence a b).functor = evaluationFunctor a b :=
  rfl

@[simp]
theorem homEquivalence_inverse (a b : B) :
    (homEquivalence a b).inverse = singletonFunctor a b :=
  rfl

@[simp]
theorem homEquivalence_unitIso (a b : B) :
    (homEquivalence a b).unitIso = unitIso a b :=
  rfl

@[simp]
theorem homEquivalence_counitIso (a b : B) :
    (homEquivalence a b).counitIso = counitIso a b :=
  rfl

/-- The actual chosen evaluation triangle. -/
theorem homEquivalence_functor_triangle (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map ((unitIso a b).hom.app p) ≫
      (counitIso a b).hom.app (pathEval p) = 𝟙 (pathEval p) :=
  (homEquivalence a b).functor_unitIso_comp p

/-- The other triangle for the same specified singleton, supplied by the native
category-equivalence API from the actual chosen first triangle. -/
theorem homEquivalence_inverse_triangle (a b : B) (f : a ⟶ b) :
    (unitIso a b).hom.app ((singletonFunctor a b).obj f) ≫
      (singletonFunctor a b).map ((counitIso a b).hom.app f) =
        𝟙 ((singletonFunctor a b).obj f) :=
  (homEquivalence a b).unit_inverse_comp f

/-- The empty word and singleton identity are different native paths. -/
theorem empty_ne_singleton_identity (a : B) :
    (Path.nil : HomCategory a a) ≠ (𝟙 a).toPath :=
  Path.nil_ne_cons Path.nil (𝟙 a)

/-- A genuine invertible 2-cell from the empty word to the singleton identity.
Unlike equal-length ladders, the induced hom-category retains this original
inverse left-unitor even though the two words have different lengths. -/
def emptyIdentityIso (a : B) :
    @CategoryTheory.Iso (HomCategory a a)
      (inferInstance : Category.{w} (HomCategory a a))
      Path.nil (𝟙 a).toPath :=
  InducedCategory.isoMk ((λ_ (𝟙 a)).symm)

@[simp]
theorem emptyIdentityIso_hom (a : B) :
    (emptyIdentityIso a).hom =
      InducedCategory.homMk (D := (a ⟶ a))
        (F := pathEval (B := B) (a := a) (b := a))
        (X := Path.nil) (Y := (𝟙 a).toPath) ((λ_ (𝟙 a)).inv) :=
  rfl

/-- A morphism between these genuinely unequal words, with no extra assumption
on `B` and no loss of its original 2-cells. -/
theorem empty_singleton_identity_hom_nonempty (a : B) :
    Nonempty (@Quiver.Hom (HomCategory a a)
      (inferInstance : Quiver.{w} (HomCategory a a))
      Path.nil (𝟙 a).toPath) :=
  ⟨(emptyIdentityIso a).hom⟩

/-- A typed name for the actual native structural path map, fixing its source
category independently of the induced hom-categories. -/
abbrev structuralPathEvaluation : LocallyDiscrete (Paths B) ⥤ᵖ B :=
  (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))

theorem structuralPathEvaluation_obj (a : B) :
    (structuralPathEvaluation (B := B)).obj
      (LocallyDiscrete.mk (C := Paths B) (a : Paths B)) = a :=
  rfl

theorem structuralPathEvaluation_map {a b : B} (p : Path a b) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    (structuralPathEvaluation (B := B)).map p₀ = pathEval p :=
  rfl

/-- Equality-induced cells in the actual induced hom-category have the same
image as the corresponding native discrete-path equality cells. -/
theorem mappedPathEquality (a b : B) {p q : HomCategory a b} (h : p = q) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    let q₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨q⟩
    (evaluationFunctor a b).map (eqToHom (C := HomCategory a b) h) =
      (structuralPathEvaluation (B := B)).map₂
        (eqToHom (show p₀ = q₀ from Discrete.ext h)) := by
  cases h
  dsimp only
  simp only [eqToHom_refl, Functor.map_id, PrelaxFunctor.map₂_id]
  rfl

/-- The same bridge for the whole chosen equality isomorphism, not only one
underlying cell. -/
theorem mappedPathEqualityIso (a b : B) {p q : HomCategory a b} (h : p = q) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    let q₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨q⟩
    (evaluationFunctor a b).mapIso (eqToIso (C := HomCategory a b) h) =
      (structuralPathEvaluation (B := B)).map₂Iso
        (eqToIso (show p₀ = q₀ from Discrete.ext h)) := by
  apply Iso.ext
  exact mappedPathEquality a b h

/-- The actual mapped source associator is evaluation of the induced
path-associativity equality isomorphism. -/
theorem mappedPathAssociator (a b c d : B)
    (p : Path a b) (q : Path b c) (r : Path c d) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    let q₀ :
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (c : Paths B) := ⟨q⟩
    let r₀ :
      LocallyDiscrete.mk (C := Paths B) (c : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (d : Paths B) := ⟨r⟩
    (evaluationFunctor a d).mapIso
        (eqToIso (C := HomCategory a d) (Path.comp_assoc p q r)) =
      (structuralPathEvaluation (B := B)).map₂Iso (α_ p₀ q₀ r₀) := by
  dsimp only
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  let q₀ :
    LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (c : Paths B) := ⟨q⟩
  let r₀ :
    LocallyDiscrete.mk (C := Paths B) (c : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (d : Paths B) := ⟨r⟩
  change (evaluationFunctor a d).mapIso
      (eqToIso (C := HomCategory a d) (Path.comp_assoc p q r)) =
    (structuralPathEvaluation (B := B)).map₂Iso
      (eqToIso (show (p₀ ≫ q₀) ≫ r₀ = p₀ ≫ (q₀ ≫ r₀) from
        Discrete.ext (Path.comp_assoc p q r)))
  exact mappedPathEqualityIso a d (Path.comp_assoc p q r)

/-- The actual mapped left unitor is evaluation of the induced left-unit
path-equality isomorphism. -/
theorem mappedPathLeftUnitor (a b : B) (p : Path a b) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    (evaluationFunctor a b).mapIso
        (eqToIso (C := HomCategory a b) (Path.nil_comp p)) =
      (structuralPathEvaluation (B := B)).map₂Iso (λ_ p₀) := by
  dsimp only
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  change (evaluationFunctor a b).mapIso
      (eqToIso (C := HomCategory a b) (Path.nil_comp p)) =
    (structuralPathEvaluation (B := B)).map₂Iso
      (eqToIso (show 𝟙 (LocallyDiscrete.mk (C := Paths B) (a : Paths B)) ≫ p₀ = p₀ from
        Discrete.ext (Path.nil_comp p)))
  exact mappedPathEqualityIso a b (Path.nil_comp p)

/-- The actual mapped right unitor is evaluation of the induced right-unit
path-equality isomorphism. This does not assert an identity functor on two-cells. -/
theorem mappedPathRightUnitor (a b : B) (p : Path a b) :
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    (evaluationFunctor a b).mapIso
        (eqToIso (C := HomCategory a b) (Path.comp_nil p)) =
      (structuralPathEvaluation (B := B)).map₂Iso (ρ_ p₀) := by
  dsimp only
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  change (evaluationFunctor a b).mapIso
      (eqToIso (C := HomCategory a b) (Path.comp_nil p)) =
    (structuralPathEvaluation (B := B)).map₂Iso
      (eqToIso (show p₀ ≫ 𝟙 (LocallyDiscrete.mk (C := Paths B) (b : Paths B)) = p₀ from
        Discrete.ext (Path.comp_nil p)))
  exact mappedPathEqualityIso a b (Path.comp_nil p)

/-- The structural concatenation cap chosen by the native free inclusion and
the actual free lift. The lift's compositor remains part of the chosen value. -/
def pathEvalConcatIso {a b c : B} (p : Path a b) (q : Path b c) :
    pathEval (p.comp q) ≅ pathEval p ≫ pathEval q :=
  let L : FreeBicategory B ⥤ᵖ B := FreeBicategory.lift (Prefunctor.id B)
  L.map₂Iso (FreeBicategory.inclusionMapCompAux p q) ≪≫
    L.mapComp (FreeBicategory.inclusionPathAux p)
      (FreeBicategory.inclusionPathAux q)

/-- Evaluation of both words followed by the actual right-first ordinary
horizontal-composition functor of the original bicategory. -/
def concatImageFunctor (a b c : B) : HomCategory a b × HomCategory b c ⥤ (a ⟶ c) :=
  (evaluationFunctor a b).prod (evaluationFunctor b c) ⋙
    Functor.uncurry.obj (Bicategory.precomposing a b c)

@[simp]
theorem concatImageFunctor_obj (a b c : B) (X : HomCategory a b × HomCategory b c) :
    (concatImageFunctor a b c).obj X = pathEval X.1 ≫ pathEval X.2 :=
  rfl

@[simp]
theorem concatImageFunctor_map (a b c : B)
    {p p' : HomCategory a b} {q q' : HomCategory b c}
    (η : p ⟶ p') (θ : q ⟶ q') :
    (concatImageFunctor a b c).map (η ×ₘ θ) =
      (η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom) :=
  rfl

/-- The native object-iso transport of the horizontal image functor.
Its object map is literally evaluation of path concatenation. -/
def concatEvaluationFunctor (a b c : B) : HomCategory a b × HomCategory b c ⥤ (a ⟶ c) :=
  (concatImageFunctor a b c).copyObj
    (fun X => pathEval (X.1.comp X.2))
    (fun X => (pathEvalConcatIso X.1 X.2).symm)

@[simp]
theorem concatEvaluationFunctor_obj (a b c : B) (X : HomCategory a b × HomCategory b c) :
    (concatEvaluationFunctor a b c).obj X = pathEval (X.1.comp X.2) :=
  rfl

/-- Concatenation into the actual induced hom-category, retaining every original
two-cell. The two functor laws are inherited from the transported ordinary functor. -/
def concatFunctor (a b c : B) : HomCategory a b × HomCategory b c ⥤ HomCategory a c where
  obj X := X.1.comp X.2
  map {X Y} f :=
    InducedCategory.homMk (D := (a ⟶ c))
      (F := pathEval (B := B) (a := a) (b := c))
      (X := X.1.comp X.2) (Y := Y.1.comp Y.2)
      ((concatEvaluationFunctor a b c).map f)
  map_id X := by
    apply InducedCategory.hom_ext
    exact (concatEvaluationFunctor a b c).map_id X
  map_comp f g := by
    apply InducedCategory.hom_ext
    exact (concatEvaluationFunctor a b c).map_comp f g

@[simp]
theorem concatFunctor_obj (a b c : B) (X : HomCategory a b × HomCategory b c) :
    (concatFunctor a b c).obj X = X.1.comp X.2 :=
  rfl

/-- The complete original two-cell formula, with the source second word and
target first word in the native right-first horizontal composition. -/
theorem concatFunctor_map (a b c : B)
    {p p' : HomCategory a b} {q q' : HomCategory b c}
    (η : p ⟶ p') (θ : q ⟶ q') :
    (concatFunctor a b c).map (η ×ₘ θ) =
      InducedCategory.homMk (D := (a ⟶ c))
        (F := pathEval (B := B) (a := a) (b := c))
        (X := p.comp q) (Y := p'.comp q')
        ((pathEvalConcatIso p q).hom ≫
          (η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom) ≫
          (pathEvalConcatIso p' q').inv) := by
  apply InducedCategory.hom_ext
  change (pathEvalConcatIso p q).hom ≫
      ((η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom)) ≫
      (pathEvalConcatIso p' q').inv =
    (pathEvalConcatIso p q).hom ≫
      (η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom) ≫
      (pathEvalConcatIso p' q').inv
  simp only [Category.assoc]

/-- The genuine ordinary evaluation natural isomorphism. It is the reverse of
the native `isoCopyObj`, with components the actual structural concatenation caps. -/
def concatEvaluationIso (a b c : B) :
    concatFunctor a b c ⋙ evaluationFunctor a c ≅ concatImageFunctor a b c := by
  change (concatImageFunctor a b c).copyObj
      (fun X => pathEval (X.1.comp X.2))
      (fun X => (pathEvalConcatIso X.1 X.2).symm) ≅ concatImageFunctor a b c
  exact ((concatImageFunctor a b c).isoCopyObj
    (fun X => pathEval (X.1.comp X.2))
    (fun X => (pathEvalConcatIso X.1 X.2).symm)).symm

@[simp]
theorem concatEvaluationIso_app (a b c : B) (X : HomCategory a b × HomCategory b c) :
    (concatEvaluationIso a b c).app X = pathEvalConcatIso X.1 X.2 := by
  apply Iso.ext
  rfl

/-- The comparison `pathEvalConcatIso` is natural in both two-cells: for `η : p ⟶ p'` and
`θ : q ⟶ q'`, the evaluation of `(concatFunctor a b c).map (η ×ₘ θ)` followed by
`(pathEvalConcatIso p' q').hom` equals
`(pathEvalConcatIso p q).hom ≫ (η.hom ▷ pathEval q ≫ pathEval p' ◁ θ.hom)`. -/
theorem concatEvaluationIso_naturality (a b c : B)
    {p p' : HomCategory a b} {q q' : HomCategory b c}
    (η : p ⟶ p') (θ : q ⟶ q') :
    (evaluationFunctor a c).map ((concatFunctor a b c).map (η ×ₘ θ)) ≫
        (pathEvalConcatIso p' q').hom =
      (pathEvalConcatIso p q).hom ≫
        ((η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom)) := by
  have h := (concatEvaluationIso a b c).hom.naturality (η ×ₘ θ)
  change (evaluationFunctor a c).map ((concatFunctor a b c).map (η ×ₘ θ)) ≫
      (pathEvalConcatIso p' q').hom =
    (pathEvalConcatIso p q).hom ≫
      ((η.hom ▷ pathEval q) ≫ (pathEval p' ◁ θ.hom)) at h
  exact h

/-- The whole chosen isomorphism is the real compositor of the native
inclusion followed by the native lift, at the native discrete path arrows. -/
theorem pathEvalConcatIso_eq_mapComp {a b c : B} (p : Path a b) (q : Path b c) :
    let I : LocallyDiscrete (Paths B) ⥤ᵖ FreeBicategory B := FreeBicategory.inclusion B
    let L : FreeBicategory B ⥤ᵖ B := FreeBicategory.lift (Prefunctor.id B)
    pathEvalConcatIso p q = (I.comp L).mapComp
      (⟨p⟩ :
        LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
          LocallyDiscrete.mk (C := Paths B) (b : Paths B))
      (⟨q⟩ :
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
          LocallyDiscrete.mk (C := Paths B) (c : Paths B)) :=
  rfl

/-- Associator compatibility for the same structural caps. The mapped source
associator retains the actual path-associativity equality transport. -/
theorem pathEvalConcatIso_associator {a b c d : B}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
      (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    let q₀ :
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (c : Paths B) := ⟨q⟩
    let r₀ :
      LocallyDiscrete.mk (C := Paths B) (c : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (d : Paths B) := ⟨r⟩
    E.map₂ (α_ p₀ q₀ r₀).hom =
      (pathEvalConcatIso (p.comp q) r).hom ≫
        (pathEvalConcatIso p q).hom ▷ pathEval r ≫
        (α_ (pathEval p) (pathEval q) (pathEval r)).hom ≫
        pathEval p ◁ (pathEvalConcatIso q r).inv ≫
        (pathEvalConcatIso p (q.comp r)).inv := by
  dsimp only
  let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
    (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  let q₀ :
    LocallyDiscrete.mk (C := Paths B) (b : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (c : Paths B) := ⟨q⟩
  let r₀ :
    LocallyDiscrete.mk (C := Paths B) (c : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (d : Paths B) := ⟨r⟩
  change E.map₂ (α_ p₀ q₀ r₀).hom =
    (E.mapComp (p₀ ≫ q₀) r₀).hom ≫ (E.mapComp p₀ q₀).hom ▷ E.map r₀ ≫
      (α_ (E.map p₀) (E.map q₀) (E.map r₀)).hom ≫
      E.map p₀ ◁ (E.mapComp q₀ r₀).inv ≫ (E.mapComp p₀ (q₀ ≫ r₀)).inv
  exact E.map₂_associator p₀ q₀ r₀

/-- Left-unitor compatibility, retaining both the source path-unitor
transport and the actual composite pseudofunctor's identity cap. -/
theorem pathEvalConcatIso_left_unitor {a b : B} (p : Path a b) :
    let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
      (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    E.map₂ (λ_ p₀).hom =
      (pathEvalConcatIso (Path.nil : Path a a) p).hom ≫
        (E.mapId (LocallyDiscrete.mk (C := Paths B) (a : Paths B))).hom ▷ pathEval p ≫
        (λ_ (pathEval p)).hom := by
  dsimp only
  let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
    (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  change E.map₂ (λ_ p₀).hom =
    (E.mapComp (𝟙 (LocallyDiscrete.mk (C := Paths B) (a : Paths B))) p₀).hom ≫
      (E.mapId (LocallyDiscrete.mk (C := Paths B) (a : Paths B))).hom ▷ E.map p₀ ≫
      (λ_ (E.map p₀)).hom
  exact E.map₂_left_unitor p₀

/-- Right-unitor compatibility for the same chosen caps, without erasing
the actual mapped source unitor or identity comparison. -/
theorem pathEvalConcatIso_right_unitor {a b : B} (p : Path a b) :
    let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
      (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
    let p₀ :
      LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
        LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
    E.map₂ (ρ_ p₀).hom =
      (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫
        pathEval p ◁ (E.mapId (LocallyDiscrete.mk (C := Paths B) (b : Paths B))).hom ≫
        (ρ_ (pathEval p)).hom := by
  dsimp only
  let E : LocallyDiscrete (Paths B) ⥤ᵖ B :=
    (FreeBicategory.inclusion B).comp (FreeBicategory.lift (Prefunctor.id B))
  let p₀ :
    LocallyDiscrete.mk (C := Paths B) (a : Paths B) ⟶
      LocallyDiscrete.mk (C := Paths B) (b : Paths B) := ⟨p⟩
  change E.map₂ (ρ_ p₀).hom =
    (E.mapComp p₀ (𝟙 (LocallyDiscrete.mk (C := Paths B) (b : Paths B)))).hom ≫
      E.map p₀ ◁ (E.mapId (LocallyDiscrete.mk (C := Paths B) (b : Paths B))).hom ≫
      (ρ_ (E.map p₀)).hom
  exact E.map₂_right_unitor p₀

/-- Evaluation of the right-associated triple of induced path hom-categories. -/
def tripleEvaluationFunctor (a b c d : B) :
    HomCategory a b × HomCategory b c × HomCategory c d ⥤
      (a ⟶ b) × (b ⟶ c) × (c ⟶ d) :=
  (evaluationFunctor a b).prod
    ((evaluationFunctor b c).prod (evaluationFunctor c d))

@[simp]
theorem tripleEvaluationFunctor_obj (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (tripleEvaluationFunctor a b c d).obj X =
      (pathEval X.1, (pathEval X.2.1, pathEval X.2.2)) :=
  rfl

/-- Left-associated actual concatenation, with a right-associated triple source. -/
def concatAssocLeftFunctor (a b c d : B) :
    HomCategory a b × HomCategory b c × HomCategory c d ⥤ HomCategory a d :=
  prod.inverseAssociator (HomCategory a b) (HomCategory b c) (HomCategory c d) ⋙
    (concatFunctor a b c).prod (𝟭 (HomCategory c d)) ⋙ concatFunctor a c d

/-- Right-associated actual concatenation on the same triple source. -/
def concatAssocRightFunctor (a b c d : B) :
    HomCategory a b × HomCategory b c × HomCategory c d ⥤ HomCategory a d :=
  (𝟭 (HomCategory a b)).prod (concatFunctor b c d) ⋙ concatFunctor a b d

/-- The complete chosen left evaluation paste, using the outer comparison
followed by the horizontal functor applied to the inner comparison. -/
def concatAssocEvalLeftIso (a b c d : B) :
    concatAssocLeftFunctor a b c d ⋙ evaluationFunctor a d ≅
      tripleEvaluationFunctor a b c d ⋙ horizontalAssocLeftFunctor a b c d := by
  let U := prod.inverseAssociator
    (HomCategory a b) (HomCategory b c) (HomCategory c d)
  let D := U ⋙ (concatFunctor a b c).prod (𝟭 (HomCategory c d))
  exact Functor.isoWhiskerLeft D (concatEvaluationIso a c d) ≪≫
    Functor.isoWhiskerLeft U
      (Functor.isoWhiskerRight
        (NatIso.prod (concatEvaluationIso a b c) (Iso.refl (evaluationFunctor c d)))
        (horizontalCompFunctor a c d))

/-- The complete chosen right evaluation paste, using the outer comparison
followed by the horizontal functor applied to the inner comparison. -/
def concatAssocEvalRightIso (a b c d : B) :
    concatAssocRightFunctor a b c d ⋙ evaluationFunctor a d ≅
      tripleEvaluationFunctor a b c d ⋙ horizontalAssocRightFunctor a b c d := by
  let D := (𝟭 (HomCategory a b)).prod (concatFunctor b c d)
  exact Functor.isoWhiskerLeft D (concatEvaluationIso a b d) ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (Iso.refl (evaluationFunctor a b)) (concatEvaluationIso b c d))
      (horizontalCompFunctor a b d)

@[simp]
theorem concatAssocEvalLeftIso_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssocEvalLeftIso a b c d).app X =
      pathEvalConcatIso (X.1.comp X.2.1) X.2.2 ≪≫
        whiskerRightIso (pathEvalConcatIso X.1 X.2.1) (pathEval X.2.2) := by
  apply Iso.ext
  change (pathEvalConcatIso (X.1.comp X.2.1) X.2.2).hom ≫
      ((pathEvalConcatIso X.1 X.2.1).hom ▷ pathEval X.2.2 ≫
        (pathEval X.1 ≫ pathEval X.2.1) ◁ 𝟙 (pathEval X.2.2)) =
    (pathEvalConcatIso (X.1.comp X.2.1) X.2.2).hom ≫
      (pathEvalConcatIso X.1 X.2.1).hom ▷ pathEval X.2.2
  simp only [whiskerLeft_id, Category.comp_id]

@[simp]
theorem concatAssocEvalRightIso_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssocEvalRightIso a b c d).app X =
      pathEvalConcatIso X.1 (X.2.1.comp X.2.2) ≪≫
        whiskerLeftIso (pathEval X.1) (pathEvalConcatIso X.2.1 X.2.2) := by
  apply Iso.ext
  change (pathEvalConcatIso X.1 (X.2.1.comp X.2.2)).hom ≫
      (𝟙 (pathEval X.1) ▷ pathEval (X.2.1.comp X.2.2) ≫
        pathEval X.1 ◁ (pathEvalConcatIso X.2.1 X.2.2).hom) =
    (pathEvalConcatIso X.1 (X.2.1.comp X.2.2)).hom ≫
      pathEval X.1 ◁ (pathEvalConcatIso X.2.1 X.2.2).hom
  simp only [id_whiskerRight, Category.id_comp]

@[simp]
theorem concatAssocEvalLeftIso_hom_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssocEvalLeftIso a b c d).hom.app X =
      (pathEvalConcatIso (X.1.comp X.2.1) X.2.2).hom ≫
        (pathEvalConcatIso X.1 X.2.1).hom ▷ pathEval X.2.2 := by
  change ((concatAssocEvalLeftIso a b c d).app X).hom = _
  rw [concatAssocEvalLeftIso_app]
  rfl

@[simp]
theorem concatAssocEvalRightIso_inv_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssocEvalRightIso a b c d).inv.app X =
      pathEval X.1 ◁ (pathEvalConcatIso X.2.1 X.2.2).inv ≫
        (pathEvalConcatIso X.1 (X.2.1.comp X.2.2)).inv := by
  change ((concatAssocEvalRightIso a b c d).app X).inv = _
  rw [concatAssocEvalRightIso_app]
  rfl

/-- The actual image associator: left evaluation paste, original bicategory
associator, then inverse right evaluation paste. -/
def concatAssocImageIso (a b c d : B) :
    concatAssocLeftFunctor a b c d ⋙ evaluationFunctor a d ≅
      concatAssocRightFunctor a b c d ⋙ evaluationFunctor a d :=
  concatAssocEvalLeftIso a b c d ≪≫
    Functor.isoWhiskerLeft (tripleEvaluationFunctor a b c d)
      (horizontalAssociatorNatIso a b c d) ≪≫
    (concatAssocEvalRightIso a b c d).symm

/-- The complete image paste is evaluation of the chosen path-associativity
equality cell. This uses the actual native compositor law and path-equality bridge. -/
theorem concatAssocImageIso_hom_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssocImageIso a b c d).hom.app X =
      (evaluationFunctor a d).map
        (eqToHom (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2)) := by
  rcases X with ⟨p, q, r⟩
  simp only [concatAssocImageIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, concatAssocEvalLeftIso_hom_app,
    concatAssocEvalRightIso_inv_app, horizontalAssociatorNatIso_hom_app,
    tripleEvaluationFunctor_obj]
  have hMapped := congrArg Iso.hom (mappedPathAssociator a b c d p q r)
  have hCap := pathEvalConcatIso_associator p q r
  dsimp only at hMapped hCap
  have h := hMapped.trans hCap
  change (evaluationFunctor a d).map
      (eqToHom (C := HomCategory a d) (Path.comp_assoc p q r)) =
    (pathEvalConcatIso (p.comp q) r).hom ≫
      (pathEvalConcatIso p q).hom ▷ pathEval r ≫
      (α_ (pathEval p) (pathEval q) (pathEval r)).hom ≫
      pathEval p ◁ (pathEvalConcatIso q r).inv ≫
      (pathEvalConcatIso p (q.comp r)).inv at h
  exact (Category.assoc
    (pathEvalConcatIso (p.comp q) r).hom
    ((pathEvalConcatIso p q).hom ▷ pathEval r)
    ((α_ (pathEval p) (pathEval q) (pathEval r)).hom ≫
      pathEval p ◁ (pathEvalConcatIso q r).inv ≫
      (pathEvalConcatIso p (q.comp r)).inv)).trans h.symm

/-- The full natural associator of actual concatenation on all original two-cells.
The components are chosen path eqToIso cells; their naturality is reflected through
the actual fully faithful evaluation functor from the constructed image NatIso. -/
def concatAssociatorNatIso (a b c d : B) :
    concatAssocLeftFunctor a b c d ≅ concatAssocRightFunctor a b c d :=
  NatIso.ofComponents
    (fun X => eqToIso (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2))
    (by
      intro X Y f
      let hV : (evaluationFunctor a d).FullyFaithful :=
        fullyFaithfulInducedFunctor (pathEval (B := B) (a := a) (b := d))
      apply hV.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change
        (evaluationFunctor a d).map ((concatAssocLeftFunctor a b c d).map f) ≫
            (evaluationFunctor a d).map
              (eqToHom (C := HomCategory a d) (Path.comp_assoc Y.1 Y.2.1 Y.2.2)) =
          (evaluationFunctor a d).map
              (eqToHom (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2)) ≫
            (evaluationFunctor a d).map ((concatAssocRightFunctor a b c d).map f)
      have h := (concatAssocImageIso a b c d).hom.naturality f
      rw [concatAssocImageIso_hom_app a b c d X,
        concatAssocImageIso_hom_app a b c d Y] at h
      change
        (evaluationFunctor a d).map ((concatAssocLeftFunctor a b c d).map f) ≫
            (evaluationFunctor a d).map
              (eqToHom (C := HomCategory a d) (Path.comp_assoc Y.1 Y.2.1 Y.2.2)) =
          (evaluationFunctor a d).map
              (eqToHom (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2)) ≫
            (evaluationFunctor a d).map ((concatAssocRightFunctor a b c d).map f) at h
      exact h)

@[simp]
theorem concatAssociatorNatIso_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssociatorNatIso a b c d).app X =
      eqToIso (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2) := by
  apply Iso.ext
  rfl

@[simp]
theorem concatAssociatorNatIso_hom_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssociatorNatIso a b c d).hom.app X =
      eqToHom (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2) :=
  rfl

@[simp]
theorem concatAssociatorNatIso_inv_app (a b c d : B)
    (X : HomCategory a b × HomCategory b c × HomCategory c d) :
    (concatAssociatorNatIso a b c d).inv.app X =
      eqToHom (C := HomCategory a d) (Path.comp_assoc X.1 X.2.1 X.2.2).symm :=
  rfl

/-- The actual structural identity cap at the explicitly indexed native path
object. The chosen mapId is retained, rather than replaced by a reflexive cap. -/
def structuralPathMapId (a : B) : pathEval (Path.nil : Path a a) ≅ 𝟙 a :=
  (structuralPathEvaluation (B := B)).mapId
    (LocallyDiscrete.mk (C := Paths B) (a : Paths B))

/-- Actual concatenation after fixing the first word to the empty word. -/
def concatLeftUnitFunctor (a b : B) : HomCategory a b ⥤ HomCategory a b :=
  CategoryTheory.Prod.sectR (C := HomCategory a a)
      (Path.nil : HomCategory a a) (HomCategory a b) ⋙
    concatFunctor a a b

/-- Actual concatenation after fixing the second word to the empty word. -/
def concatRightUnitFunctor (a b : B) : HomCategory a b ⥤ HomCategory a b :=
  CategoryTheory.Prod.sectL (HomCategory a b) (D := HomCategory b b)
      (Path.nil : HomCategory b b) ⋙
    concatFunctor a b b

@[simp]
theorem concatLeftUnitFunctor_obj (a b : B) (p : HomCategory a b) :
    (concatLeftUnitFunctor a b).obj p = (Path.nil : Path a a).comp p :=
  rfl

@[simp]
theorem concatRightUnitFunctor_obj (a b : B) (p : HomCategory a b) :
    (concatRightUnitFunctor a b).obj p = p.comp (Path.nil : Path b b) :=
  rfl

/-- Restricting the ordinary uncurried horizontal functor inserts a whiskered
identity. Its removal is a genuine natural isomorphism with identity components. -/
def concatLeftUnitImageReferenceIso (a b : B) :
    CategoryTheory.Prod.sectR (C := HomCategory a a)
        (Path.nil : HomCategory a a) (HomCategory a b) ⋙ concatImageFunctor a a b ≅
      evaluationFunctor a b ⋙ Bicategory.precomp b (pathEval (Path.nil : Path a a)) :=
  NatIso.ofComponents
    (fun p => Iso.refl (pathEval (Path.nil : Path a a) ≫ pathEval p))
    (by
      intro p q η
      change
        ((𝟙 (pathEval (Path.nil : Path a a)) ▷ pathEval p) ≫
            (pathEval (Path.nil : Path a a) ◁ η.hom)) ≫
          𝟙 (pathEval (Path.nil : Path a a) ≫ pathEval q) =
        𝟙 (pathEval (Path.nil : Path a a) ≫ pathEval p) ≫
          (pathEval (Path.nil : Path a a) ◁ η.hom)
      simp only [id_whiskerRight, Category.id_comp, Category.comp_id])

/-- The analogous normalization in the second fixed factor, using actual
whiskering of its identity two-cell rather than an object-only functor equality. -/
def concatRightUnitImageReferenceIso (a b : B) :
    CategoryTheory.Prod.sectL (HomCategory a b) (D := HomCategory b b)
        (Path.nil : HomCategory b b) ⋙ concatImageFunctor a b b ≅
      evaluationFunctor a b ⋙ Bicategory.postcomp a (pathEval (Path.nil : Path b b)) :=
  NatIso.ofComponents
    (fun p => Iso.refl (pathEval p ≫ pathEval (Path.nil : Path b b)))
    (by
      intro p q η
      change
        ((η.hom ▷ pathEval (Path.nil : Path b b)) ≫
            (pathEval q ◁ 𝟙 (pathEval (Path.nil : Path b b)))) ≫
          𝟙 (pathEval q ≫ pathEval (Path.nil : Path b b)) =
        𝟙 (pathEval p ≫ pathEval (Path.nil : Path b b)) ≫
          (η.hom ▷ pathEval (Path.nil : Path b b))
      simp only [whiskerLeft_id, Category.comp_id, Category.id_comp])

@[simp]
theorem concatLeftUnitImageReferenceIso_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitImageReferenceIso a b).app p =
      Iso.refl (pathEval (Path.nil : Path a a) ≫ pathEval p) := by
  apply Iso.ext
  rfl

@[simp]
theorem concatRightUnitImageReferenceIso_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitImageReferenceIso a b).app p =
      Iso.refl (pathEval p ≫ pathEval (Path.nil : Path b b)) := by
  apply Iso.ext
  rfl

/-- The full left-unit image paste. All four stages are actual natural
isomorphisms, including the whiskering of the chosen structural identity cap. -/
def concatLeftUnitImageIso (a b : B) :
    concatLeftUnitFunctor a b ⋙ evaluationFunctor a b ≅ evaluationFunctor a b := by
  let L := CategoryTheory.Prod.sectR (C := HomCategory a a)
    (Path.nil : HomCategory a a) (HomCategory a b)
  exact Functor.isoWhiskerLeft L (concatEvaluationIso a a b) ≪≫
    concatLeftUnitImageReferenceIso a b ≪≫
    Functor.isoWhiskerLeft (evaluationFunctor a b)
      ((Bicategory.precomposing a a b).mapIso (structuralPathMapId a)) ≪≫
    Functor.isoWhiskerLeft (evaluationFunctor a b) (Bicategory.leftUnitorNatIso a b)

/-- The full right-unit image paste, retaining the actual mapped identity cap. -/
def concatRightUnitImageIso (a b : B) :
    concatRightUnitFunctor a b ⋙ evaluationFunctor a b ≅ evaluationFunctor a b := by
  let R := CategoryTheory.Prod.sectL (HomCategory a b) (D := HomCategory b b)
    (Path.nil : HomCategory b b)
  exact Functor.isoWhiskerLeft R (concatEvaluationIso a b b) ≪≫
    concatRightUnitImageReferenceIso a b ≪≫
    Functor.isoWhiskerLeft (evaluationFunctor a b)
      ((Bicategory.postcomposing a b b).mapIso (structuralPathMapId b)) ≪≫
    Functor.isoWhiskerLeft (evaluationFunctor a b) (Bicategory.rightUnitorNatIso a b)

/-- The literal chosen left-unit image component, with the structural identity
cap retained as a whole isomorphism between its actual native endpoints. -/
@[simp]
theorem concatLeftUnitImageIso_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitImageIso a b).app p =
      pathEvalConcatIso (Path.nil : Path a a) p ≪≫
        whiskerRightIso (structuralPathMapId a) (pathEval p) ≪≫ λ_ (pathEval p) := by
  apply Iso.ext
  change
    (pathEvalConcatIso (Path.nil : Path a a) p).hom ≫ 𝟙 _ ≫
        (structuralPathMapId a).hom ▷ pathEval p ≫ (λ_ (pathEval p)).hom =
      (pathEvalConcatIso (Path.nil : Path a a) p).hom ≫
        (structuralPathMapId a).hom ▷ pathEval p ≫ (λ_ (pathEval p)).hom
  simp only [Category.id_comp]

/-- The literal chosen right-unit image component, including the original rho. -/
@[simp]
theorem concatRightUnitImageIso_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitImageIso a b).app p =
      pathEvalConcatIso p (Path.nil : Path b b) ≪≫
        whiskerLeftIso (pathEval p) (structuralPathMapId b) ≪≫ ρ_ (pathEval p) := by
  apply Iso.ext
  change
    (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫ 𝟙 _ ≫
        pathEval p ◁ (structuralPathMapId b).hom ≫ (ρ_ (pathEval p)).hom =
      (pathEvalConcatIso p (Path.nil : Path b b)).hom ≫
        pathEval p ◁ (structuralPathMapId b).hom ≫ (ρ_ (pathEval p)).hom
  simp only [Category.id_comp]

/-- The full left-unit image component is the actual evaluation of the chosen
path-equality cell, by the native mapId/compositor law and mapped equality bridge. -/
theorem concatLeftUnitImageIso_hom_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitImageIso a b).hom.app p =
      (evaluationFunctor a b).map
        (eqToHom (C := HomCategory a b) (Path.nil_comp p)) := by
  have hMapped := congrArg Iso.hom (mappedPathLeftUnitor a b p)
  have hCap := pathEvalConcatIso_left_unitor p
  dsimp only at hMapped hCap
  have h := hMapped.trans hCap
  have hApp := congrArg Iso.hom (concatLeftUnitImageIso_app a b p)
  exact hApp.trans h.symm

/-- At a path `p : HomCategory a b`, the forward component of
`concatRightUnitImageIso a b` is `evaluationFunctor a b` applied to the equality cell
`eqToHom (Path.comp_nil p)`, from `p.comp Path.nil` to `p`. -/
theorem concatRightUnitImageIso_hom_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitImageIso a b).hom.app p =
      (evaluationFunctor a b).map
        (eqToHom (C := HomCategory a b) (Path.comp_nil p)) := by
  have hMapped := congrArg Iso.hom (mappedPathRightUnitor a b p)
  have hCap := pathEvalConcatIso_right_unitor p
  dsimp only at hMapped hCap
  have h := hMapped.trans hCap
  have hApp := congrArg Iso.hom (concatRightUnitImageIso_app a b p)
  exact hApp.trans h.symm

/-- The full left unitor of concatenation on all original two-cells. Its
components are exactly the native path-left-unit equality isomorphisms. -/
def concatLeftUnitorNatIso (a b : B) :
    concatLeftUnitFunctor a b ≅ 𝟭 (HomCategory a b) :=
  NatIso.ofComponents
    (fun p => eqToIso (C := HomCategory a b) (Path.nil_comp p))
    (by
      intro p q η
      let hV : (evaluationFunctor a b).FullyFaithful :=
        fullyFaithfulInducedFunctor (pathEval (B := B) (a := a) (b := b))
      apply hV.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change (evaluationFunctor a b).map ((concatLeftUnitFunctor a b).map η) ≫
          (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.nil_comp q)) =
        (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.nil_comp p)) ≫
          (evaluationFunctor a b).map η
      have h := (concatLeftUnitImageIso a b).hom.naturality η
      rw [concatLeftUnitImageIso_hom_app a b p,
        concatLeftUnitImageIso_hom_app a b q] at h
      change (evaluationFunctor a b).map ((concatLeftUnitFunctor a b).map η) ≫
          (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.nil_comp q)) =
        (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.nil_comp p)) ≫
          (evaluationFunctor a b).map η at h
      exact h)

/-- The full right unitor of concatenation on all original two-cells. Its
naturality is reflected from the genuine right-unit image paste. -/
def concatRightUnitorNatIso (a b : B) :
    concatRightUnitFunctor a b ≅ 𝟭 (HomCategory a b) :=
  NatIso.ofComponents
    (fun p => eqToIso (C := HomCategory a b) (Path.comp_nil p))
    (by
      intro p q η
      let hV : (evaluationFunctor a b).FullyFaithful :=
        fullyFaithfulInducedFunctor (pathEval (B := B) (a := a) (b := b))
      apply hV.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      change (evaluationFunctor a b).map ((concatRightUnitFunctor a b).map η) ≫
          (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.comp_nil q)) =
        (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.comp_nil p)) ≫
          (evaluationFunctor a b).map η
      have h := (concatRightUnitImageIso a b).hom.naturality η
      rw [concatRightUnitImageIso_hom_app a b p,
        concatRightUnitImageIso_hom_app a b q] at h
      change (evaluationFunctor a b).map ((concatRightUnitFunctor a b).map η) ≫
          (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.comp_nil q)) =
        (evaluationFunctor a b).map
            (eqToHom (C := HomCategory a b) (Path.comp_nil p)) ≫
          (evaluationFunctor a b).map η at h
      exact h)

@[simp]
theorem concatLeftUnitorNatIso_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitorNatIso a b).app p =
      eqToIso (C := HomCategory a b) (Path.nil_comp p) := by
  apply Iso.ext
  rfl

@[simp]
theorem concatRightUnitorNatIso_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitorNatIso a b).app p =
      eqToIso (C := HomCategory a b) (Path.comp_nil p) := by
  apply Iso.ext
  rfl

@[simp]
theorem concatLeftUnitorNatIso_hom_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitorNatIso a b).hom.app p =
      eqToHom (C := HomCategory a b) (Path.nil_comp p) :=
  rfl

@[simp]
theorem concatRightUnitorNatIso_hom_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitorNatIso a b).hom.app p =
      eqToHom (C := HomCategory a b) (Path.comp_nil p) :=
  rfl

@[simp]
theorem concatLeftUnitorNatIso_inv_app (a b : B) (p : HomCategory a b) :
    (concatLeftUnitorNatIso a b).inv.app p =
      eqToHom (C := HomCategory a b) (Path.nil_comp p).symm :=
  rfl

@[simp]
theorem concatRightUnitorNatIso_inv_app (a b : B) (p : HomCategory a b) :
    (concatRightUnitorNatIso a b).inv.app p =
      eqToHom (C := HomCategory a b) (Path.comp_nil p).symm :=
  rfl

/-- Naturality of the actual left-unit concatenation functor for arbitrary
original two-cells in the induced hom-category. -/
theorem concatLeftUnitorNatIso_naturality (a b : B)
    {p q : HomCategory a b} (η : p ⟶ q) :
    (concatLeftUnitFunctor a b).map η ≫
        eqToHom (C := HomCategory a b) (Path.nil_comp q) =
      eqToHom (C := HomCategory a b) (Path.nil_comp p) ≫ η :=
  (concatLeftUnitorNatIso a b).hom.naturality η

/-- Naturality of the actual right-unit concatenation functor. This uses the
constructed full natural isomorphism rather than a map-level unity assumption. -/
theorem concatRightUnitorNatIso_naturality (a b : B)
    {p q : HomCategory a b} (η : p ⟶ q) :
    (concatRightUnitFunctor a b).map η ≫
        eqToHom (C := HomCategory a b) (Path.comp_nil q) =
      eqToHom (C := HomCategory a b) (Path.comp_nil p) ≫ η :=
  (concatRightUnitorNatIso a b).hom.naturality η

/-- The actual ordinary concatenation functor after fixing its first word.
No bicategory structure on strings is required to define this functor. -/
def concatWhiskerLeftFunctor (a b c : B) (p : HomCategory a b) :
    HomCategory b c ⥤ HomCategory a c :=
  CategoryTheory.Prod.sectR (C := HomCategory a b) p (HomCategory b c) ⋙
    concatFunctor a b c

/-- The actual ordinary concatenation functor after fixing its second word. -/
def concatWhiskerRightFunctor (a b c : B) (q : HomCategory b c) :
    HomCategory a b ⥤ HomCategory a c :=
  CategoryTheory.Prod.sectL (HomCategory a b) (D := HomCategory b c) q ⋙
    concatFunctor a b c

@[simp]
theorem concatWhiskerLeftFunctor_obj (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    (concatWhiskerLeftFunctor a b c p).obj q = p.comp q :=
  rfl

@[simp]
theorem concatWhiskerRightFunctor_obj (a b c : B)
    (q : HomCategory b c) (p : HomCategory a b) :
    (concatWhiskerRightFunctor a b c q).obj p = p.comp q :=
  rfl

/-- For fixed `p`, `concatWhiskerLeftFunctor a b c p` sends `η : q ⟶ q'` to
`(concatFunctor a b c).map (𝟙 p ×ₘ η)`, from `p.comp q` to `p.comp q'`. -/
theorem concatWhiskerLeftFunctor_map_eq (a b c : B) (p : HomCategory a b)
    {q q' : HomCategory b c} (η : q ⟶ q') :
    (concatWhiskerLeftFunctor a b c p).map η =
      (concatFunctor a b c).map (𝟙 p ×ₘ η) :=
  rfl

/-- For fixed `q`, `concatWhiskerRightFunctor a b c q` sends `η : p ⟶ p'` to
`(concatFunctor a b c).map (η ×ₘ 𝟙 q)`, from `p.comp q` to `p'.comp q`. -/
theorem concatWhiskerRightFunctor_map_eq (a b c : B) (q : HomCategory b c)
    {p p' : HomCategory a b} (η : p ⟶ p') :
    (concatWhiskerRightFunctor a b c q).map η =
      (concatFunctor a b c).map (η ×ₘ 𝟙 q) :=
  rfl

/-- For fixed `p`, the image of `η : q ⟶ q'` is the induced cell from
`p.comp q` to `p.comp q'` represented by `(pathEvalConcatIso p q).hom`, followed by
`pathEval p ◁ η.hom`, followed by `(pathEvalConcatIso p q').inv`. Both endpoint
comparison isomorphisms are the specified concatenation evaluations. -/
theorem concatWhiskerLeftFunctor_map (a b c : B) (p : HomCategory a b)
    {q q' : HomCategory b c} (η : q ⟶ q') :
    (concatWhiskerLeftFunctor a b c p).map η =
      InducedCategory.homMk (D := (a ⟶ c))
        (F := pathEval (B := B) (a := a) (b := c))
        (X := p.comp q) (Y := p.comp q')
        ((pathEvalConcatIso p q).hom ≫ (pathEval p ◁ η.hom) ≫
          (pathEvalConcatIso p q').inv) := by
  apply InducedCategory.hom_ext
  change
    (pathEvalConcatIso p q).hom ≫
        ((𝟙 (pathEval p) ▷ pathEval q) ≫ (pathEval p ◁ η.hom)) ≫
        (pathEvalConcatIso p q').inv =
      (pathEvalConcatIso p q).hom ≫ (pathEval p ◁ η.hom) ≫
        (pathEvalConcatIso p q').inv
  simp only [Bicategory.id_whiskerRight, Category.id_comp]

/-- For fixed `q`, the image of `η : p ⟶ p'` is the induced cell from
`p.comp q` to `p'.comp q` represented by `(pathEvalConcatIso p q).hom`, followed by
`η.hom ▷ pathEval q`, followed by `(pathEvalConcatIso p' q).inv`. Both endpoint
comparison isomorphisms are the specified concatenation evaluations. -/
theorem concatWhiskerRightFunctor_map (a b c : B) (q : HomCategory b c)
    {p p' : HomCategory a b} (η : p ⟶ p') :
    (concatWhiskerRightFunctor a b c q).map η =
      InducedCategory.homMk (D := (a ⟶ c))
        (F := pathEval (B := B) (a := a) (b := c))
        (X := p.comp q) (Y := p'.comp q)
        ((pathEvalConcatIso p q).hom ≫ (η.hom ▷ pathEval q) ≫
          (pathEvalConcatIso p' q).inv) := by
  apply InducedCategory.hom_ext
  change
    (pathEvalConcatIso p q).hom ≫
        ((η.hom ▷ pathEval q) ≫ (pathEval p' ◁ 𝟙 (pathEval q))) ≫
        (pathEvalConcatIso p' q).inv =
      (pathEvalConcatIso p q).hom ≫ (η.hom ▷ pathEval q) ≫
        (pathEvalConcatIso p' q).inv
  simp only [Bicategory.whiskerLeft_id, Category.comp_id]

/-- The equality-cell image in the first fixed factor is the literal
concatenated word equality, by the native ordinary-functor map theorem. -/
private theorem concatWhiskerLeftFunctor_map_eqToHom (a b c : B) (p : HomCategory a b)
    {q q' : HomCategory b c} (h : q = q') :
    (concatWhiskerLeftFunctor a b c p).map
        (eqToHom (C := HomCategory b c) h) =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory b c => p.comp r) h) :=
  CategoryTheory.eqToHom_map (concatWhiskerLeftFunctor a b c p) h

/-- The analogous equality-cell image in the second fixed factor. -/
private theorem concatWhiskerRightFunctor_map_eqToHom (a b c : B) (q : HomCategory b c)
    {p p' : HomCategory a b} (h : p = p') :
    (concatWhiskerRightFunctor a b c q).map
        (eqToHom (C := HomCategory a b) h) =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory a b => r.comp q) h) :=
  CategoryTheory.eqToHom_map (concatWhiskerRightFunctor a b c q) h

/-- The reverse equality-cell image in the first fixed factor. The only
proof irrelevance here is for the two presentations of the same word equality. -/
private theorem concatWhiskerLeftFunctor_map_eqToHom_symm (a b c : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (h : q = q') :
    (concatWhiskerLeftFunctor a b c p).map
        (eqToHom (C := HomCategory b c) h.symm) =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory b c => p.comp r) h).symm :=
  CategoryTheory.eqToHom_map (concatWhiskerLeftFunctor a b c p) h.symm

/-- The reverse equality-cell image in the second fixed factor. -/
private theorem concatWhiskerRightFunctor_map_eqToHom_symm (a b c : B)
    (q : HomCategory b c) {p p' : HomCategory a b} (h : p = p') :
    (concatWhiskerRightFunctor a b c q).map
        (eqToHom (C := HomCategory a b) h.symm) =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory a b => r.comp q) h).symm :=
  CategoryTheory.eqToHom_map (concatWhiskerRightFunctor a b c q) h.symm

/-- The whole chosen equality isomorphism is preserved with its literal
concatenated endpoints, not merely up to an unspecified isomorphism. -/
private theorem concatWhiskerLeftFunctor_mapIso_eqToIso (a b c : B) (p : HomCategory a b)
    {q q' : HomCategory b c} (h : q = q') :
    (concatWhiskerLeftFunctor a b c p).mapIso
        (eqToIso (C := HomCategory b c) h) =
      eqToIso (C := HomCategory a c)
        (congrArg (fun r : HomCategory b c => p.comp r) h) :=
  CategoryTheory.eqToIso_map (concatWhiskerLeftFunctor a b c p) h

/-- The whole chosen equality-isomorphism image in the second fixed factor. -/
private theorem concatWhiskerRightFunctor_mapIso_eqToIso (a b c : B) (q : HomCategory b c)
    {p p' : HomCategory a b} (h : p = p') :
    (concatWhiskerRightFunctor a b c q).mapIso
        (eqToIso (C := HomCategory a b) h) =
      eqToIso (C := HomCategory a c)
        (congrArg (fun r : HomCategory a b => r.comp q) h) :=
  CategoryTheory.eqToIso_map (concatWhiskerRightFunctor a b c q) h

/-- The forward cell of the whole equality-isomorphism image on the left. -/
private theorem concatWhiskerLeftFunctor_mapIso_eqToIso_hom (a b c : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (h : q = q') :
    ((concatWhiskerLeftFunctor a b c p).mapIso
        (eqToIso (C := HomCategory b c) h)).hom =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory b c => p.comp r) h) :=
  concatWhiskerLeftFunctor_map_eqToHom a b c p h

/-- The forward cell of the whole equality-isomorphism image on the right. -/
private theorem concatWhiskerRightFunctor_mapIso_eqToIso_hom (a b c : B)
    (q : HomCategory b c) {p p' : HomCategory a b} (h : p = p') :
    ((concatWhiskerRightFunctor a b c q).mapIso
        (eqToIso (C := HomCategory a b) h)).hom =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory a b => r.comp q) h) :=
  concatWhiskerRightFunctor_map_eqToHom a b c q h

/-- The inverse cell of the whole equality-isomorphism image on the left. -/
private theorem concatWhiskerLeftFunctor_mapIso_eqToIso_inv (a b c : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (h : q = q') :
    ((concatWhiskerLeftFunctor a b c p).mapIso
        (eqToIso (C := HomCategory b c) h)).inv =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory b c => p.comp r) h).symm :=
  concatWhiskerLeftFunctor_map_eqToHom_symm a b c p h

/-- The inverse cell of the whole equality-isomorphism image on the right. -/
private theorem concatWhiskerRightFunctor_mapIso_eqToIso_inv (a b c : B)
    (q : HomCategory b c) {p p' : HomCategory a b} (h : p = p') :
    ((concatWhiskerRightFunctor a b c q).mapIso
        (eqToIso (C := HomCategory a b) h)).inv =
      eqToHom (C := HomCategory a c)
        (congrArg (fun r : HomCategory a b => r.comp q) h).symm :=
  concatWhiskerRightFunctor_map_eqToHom_symm a b c q h

end CategoryTheory.Bicategory.StrictificationHom

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver
open scoped CategoryTheory.Prod

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- `concatAssocLeftFunctor` sends `𝟙 p ×ₘ (𝟙 q ×ₘ η)` to the image of `η` under
`concatWhiskerLeftFunctor a c d (p.comp q)`, from `(p.comp q).comp r` to
`(p.comp q).comp r'`. The proof uses `concatFunctor a b c` applied to the product
identity and its `map_id` equation before the outer map. -/
theorem concatAssocLeft_map_third (a b c d : B)
    (p : HomCategory a b) (q : HomCategory b c)
    {r r' : HomCategory c d} (η : r ⟶ r') :
    (concatAssocLeftFunctor a b c d).map (𝟙 p ×ₘ (𝟙 q ×ₘ η)) =
      (concatWhiskerLeftFunctor a c d (p.comp q)).map η := by
  let H : Category.{w} (HomCategory a c) :=
    (inferInstance : Category.{w}
      (InducedCategory (a ⟶ c) (pathEval (B := B) (a := a) (b := c))))
  have hId := (concatFunctor a b c).map_id (p, q)
  have h := congrArg
    (fun ξ : @Quiver.Hom (HomCategory a c) H.toCategoryStruct.toQuiver
        ((concatFunctor a b c).obj (p, q)) ((concatFunctor a b c).obj (p, q)) =>
      (concatFunctor a c d).map (ξ ×ₘ η)) hId
  change (concatFunctor a c d).map
      ((concatFunctor a b c).map (𝟙 p ×ₘ 𝟙 q) ×ₘ η) =
    (concatWhiskerLeftFunctor a c d (p.comp q)).map η
  simp only [CategoryTheory.prod_id] at h
  change (concatFunctor a c d).map
      ((concatFunctor a b c).map (𝟙 p ×ₘ 𝟙 q) ×ₘ η) =
    (concatWhiskerLeftFunctor a c d (p.comp q)).map η at h
  exact h

/-- `concatAssocRightFunctor` sends `𝟙 p ×ₘ (𝟙 q ×ₘ η)` to the image of `η` under
`concatWhiskerLeftFunctor b c d q`, then under `concatWhiskerLeftFunctor a b d p`,
from `p.comp (q.comp r)` to `p.comp (q.comp r')`. -/
theorem concatAssocRight_map_third (a b c d : B)
    (p : HomCategory a b) (q : HomCategory b c)
    {r r' : HomCategory c d} (η : r ⟶ r') :
    (concatAssocRightFunctor a b c d).map (𝟙 p ×ₘ (𝟙 q ×ₘ η)) =
      (concatWhiskerLeftFunctor a b d p).map
        ((concatWhiskerLeftFunctor b c d q).map η) :=
  rfl

/-- `concatAssocLeftFunctor` sends `η ×ₘ (𝟙 q ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor a b c q`, then under `concatWhiskerRightFunctor a c d r`,
from `(p.comp q).comp r` to `(p'.comp q).comp r`. -/
theorem concatAssocLeft_map_first (a b c d : B)
    {p p' : HomCategory a b} (η : p ⟶ p')
    (q : HomCategory b c) (r : HomCategory c d) :
    (concatAssocLeftFunctor a b c d).map (η ×ₘ (𝟙 q ×ₘ 𝟙 r)) =
      (concatWhiskerRightFunctor a c d r).map
        ((concatWhiskerRightFunctor a b c q).map η) :=
  rfl

/-- `concatAssocRightFunctor` sends `η ×ₘ (𝟙 q ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor a b d (q.comp r)`, from `p.comp (q.comp r)` to
`p'.comp (q.comp r)`. The proof uses `concatFunctor b c d` applied to the product
identity and its `map_id` equation before the outer map. -/
theorem concatAssocRight_map_first (a b c d : B)
    {p p' : HomCategory a b} (η : p ⟶ p')
    (q : HomCategory b c) (r : HomCategory c d) :
    (concatAssocRightFunctor a b c d).map (η ×ₘ (𝟙 q ×ₘ 𝟙 r)) =
      (concatWhiskerRightFunctor a b d (q.comp r)).map η := by
  let H : Category.{w} (HomCategory b d) :=
    (inferInstance : Category.{w}
      (InducedCategory (b ⟶ d) (pathEval (B := B) (a := b) (b := d))))
  have hId := (concatFunctor b c d).map_id (q, r)
  have h := congrArg
    (fun ξ : @Quiver.Hom (HomCategory b d) H.toCategoryStruct.toQuiver
        ((concatFunctor b c d).obj (q, r)) ((concatFunctor b c d).obj (q, r)) =>
      (concatFunctor a b d).map (η ×ₘ ξ)) hId
  change (concatFunctor a b d).map
      (η ×ₘ (concatFunctor b c d).map (𝟙 q ×ₘ 𝟙 r)) =
    (concatWhiskerRightFunctor a b d (q.comp r)).map η
  simp only [CategoryTheory.prod_id] at h
  change (concatFunctor a b d).map
      (η ×ₘ (concatFunctor b c d).map (𝟙 q ×ₘ 𝟙 r)) =
    (concatWhiskerRightFunctor a b d (q.comp r)).map η at h
  exact h

/-- `concatAssocLeftFunctor` sends `𝟙 p ×ₘ (η ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerLeftFunctor a b c p`, then under `concatWhiskerRightFunctor a c d r`,
from `(p.comp q).comp r` to `(p.comp q').comp r`. -/
theorem concatAssocLeft_map_middle (a b c d : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q')
    (r : HomCategory c d) :
    (concatAssocLeftFunctor a b c d).map (𝟙 p ×ₘ (η ×ₘ 𝟙 r)) =
      (concatWhiskerRightFunctor a c d r).map
        ((concatWhiskerLeftFunctor a b c p).map η) :=
  rfl

/-- `concatAssocRightFunctor` sends `𝟙 p ×ₘ (η ×ₘ 𝟙 r)` to the image of `η` under
`concatWhiskerRightFunctor b c d r`, then under `concatWhiskerLeftFunctor a b d p`,
from `p.comp (q.comp r)` to `p.comp (q'.comp r)`. -/
theorem concatAssocRight_map_middle (a b c d : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q')
    (r : HomCategory c d) :
    (concatAssocRightFunctor a b c d).map (𝟙 p ×ₘ (η ×ₘ 𝟙 r)) =
      (concatWhiskerLeftFunctor a b d p).map
        ((concatWhiskerRightFunctor b c d r).map η) :=
  rfl

/-- Unit conjugation on the left, from the actual full unitor NatIso. -/
theorem concat_id_whiskerLeft (a b : B)
    {p p' : HomCategory a b} (η : p ⟶ p') :
    (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map η =
      ((concatLeftUnitorNatIso a b).app p).hom ≫ η ≫
        ((concatLeftUnitorNatIso a b).app p').inv := by
  have h := (NatIso.naturality_2 (concatLeftUnitorNatIso a b) η).symm
  change
    (concatWhiskerLeftFunctor a a b (Path.nil : HomCategory a a)).map η =
      ((concatLeftUnitorNatIso a b).app p).hom ≫ η ≫
        ((concatLeftUnitorNatIso a b).app p').inv at h
  exact h

/-- Unit conjugation on the right, without an assumed identity map on two-cells. -/
theorem concat_whiskerRight_id (a b : B)
    {p p' : HomCategory a b} (η : p ⟶ p') :
    (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map η =
      ((concatRightUnitorNatIso a b).app p).hom ≫ η ≫
        ((concatRightUnitorNatIso a b).app p').inv := by
  have h := (NatIso.naturality_2 (concatRightUnitorNatIso a b) η).symm
  change
    (concatWhiskerRightFunctor a b b (Path.nil : HomCategory b b)).map η =
      ((concatRightUnitorNatIso a b).app p).hom ≫ η ≫
        ((concatRightUnitorNatIso a b).app p').inv at h
  exact h

/-- Left whiskering by a concatenation `p.comp q` is conjugate, by the concatenation associator, to
whiskering by `q` and then by `p`:
`(concatWhiskerLeftFunctor a c d (p.comp q)).map η = α_{p,q,r}.hom ≫ p ◁ (q ◁ η) ≫ α_{p,q,r'}.inv`,
where `α = concatAssociatorNatIso a b c d` and `p ◁ –` is `(concatWhiskerLeftFunctor _ _ _ p).map`.
-/
theorem concat_comp_whiskerLeft (a b c d : B)
    (p : HomCategory a b) (q : HomCategory b c)
    {r r' : HomCategory c d} (η : r ⟶ r') :
    (concatWhiskerLeftFunctor a c d (p.comp q)).map η =
      ((concatAssociatorNatIso a b c d).app (p, (q, r))).hom ≫
        (concatWhiskerLeftFunctor a b d p).map
          ((concatWhiskerLeftFunctor b c d q).map η) ≫
        ((concatAssociatorNatIso a b c d).app (p, (q, r'))).inv := by
  have h := (NatIso.naturality_2 (concatAssociatorNatIso a b c d)
    (𝟙 p ×ₘ (𝟙 q ×ₘ η))).symm
  rw [concatAssocLeft_map_third, concatAssocRight_map_third] at h
  exact h

/-- Composition of right whiskers, from the first-variable associator naturality. -/
theorem concat_whiskerRight_comp (a b c d : B)
    {p p' : HomCategory a b} (η : p ⟶ p')
    (q : HomCategory b c) (r : HomCategory c d) :
    (concatWhiskerRightFunctor a b d (q.comp r)).map η =
      ((concatAssociatorNatIso a b c d).app (p, (q, r))).inv ≫
        (concatWhiskerRightFunctor a c d r).map
          ((concatWhiskerRightFunctor a b c q).map η) ≫
        ((concatAssociatorNatIso a b c d).app (p', (q, r))).hom := by
  have h := (NatIso.naturality_1 (concatAssociatorNatIso a b c d)
    (η ×ₘ (𝟙 q ×ₘ 𝟙 r))).symm
  rw [concatAssocLeft_map_first, concatAssocRight_map_first] at h
  exact h

/-- Mixed whiskering, from the middle-variable associator naturality. -/
theorem concat_whisker_assoc (a b c d : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q')
    (r : HomCategory c d) :
    (concatWhiskerRightFunctor a c d r).map
        ((concatWhiskerLeftFunctor a b c p).map η) =
      ((concatAssociatorNatIso a b c d).app (p, (q, r))).hom ≫
        (concatWhiskerLeftFunctor a b d p).map
          ((concatWhiskerRightFunctor b c d r).map η) ≫
        ((concatAssociatorNatIso a b c d).app (p, (q', r))).inv := by
  have h := (NatIso.naturality_2 (concatAssociatorNatIso a b c d)
    (𝟙 p ×ₘ (η ×ₘ 𝟙 r))).symm
  rw [concatAssocLeft_map_middle, concatAssocRight_map_middle] at h
  exact h

/-- Exchange for all original two-cells follows from the actual concatenation
functor on the product category and its composition law. -/
theorem concat_whisker_exchange (a b c : B)
    {p p' : HomCategory a b} {q q' : HomCategory b c}
    (η : p ⟶ p') (θ : q ⟶ q') :
    (concatWhiskerLeftFunctor a b c p).map θ ≫
        (concatWhiskerRightFunctor a b c q').map η =
      (concatWhiskerRightFunctor a b c q).map η ≫
        (concatWhiskerLeftFunctor a b c p').map θ := by
  change (concatFunctor a b c).map (𝟙 p ×ₘ θ) ≫
      (concatFunctor a b c).map (η ×ₘ 𝟙 q') =
    (concatFunctor a b c).map (η ×ₘ 𝟙 q) ≫
      (concatFunctor a b c).map (𝟙 p' ×ₘ θ)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp only [CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]

/-- The pentagon for the chosen path associators. Every map is an actual
ordinary restricted functor map. Only equalities between path words are compared. -/
theorem concat_pentagon (a b c d e : B)
    (p : HomCategory a b) (q : HomCategory b c)
    (r : HomCategory c d) (s : HomCategory d e) :
    (concatWhiskerRightFunctor a d e s).map
          (((concatAssociatorNatIso a b c d).app (p, (q, r))).hom) ≫
        ((concatAssociatorNatIso a b d e).app (p, (q.comp r, s))).hom ≫
        (concatWhiskerLeftFunctor a b e p).map
          (((concatAssociatorNatIso b c d e).app (q, (r, s))).hom) =
      ((concatAssociatorNatIso a c d e).app (p.comp q, (r, s))).hom ≫
        ((concatAssociatorNatIso a b c e).app (p, (q, r.comp s))).hom := by
  change
    (concatWhiskerRightFunctor a d e s).map
          (eqToHom (C := HomCategory a d) (Path.comp_assoc p q r)) ≫
        eqToHom (C := HomCategory a e) (Path.comp_assoc p (q.comp r) s) ≫
        (concatWhiskerLeftFunctor a b e p).map
          (eqToHom (C := HomCategory b e) (Path.comp_assoc q r s)) =
      eqToHom (C := HomCategory a e) (Path.comp_assoc (p.comp q) r s) ≫
        eqToHom (C := HomCategory a e) (Path.comp_assoc p q (r.comp s))
  let h1 :
      (((p.comp q).comp r).comp s : HomCategory a e) =
        (p.comp (q.comp r)).comp s :=
    congrArg (fun t : HomCategory a d => t.comp s) (Path.comp_assoc p q r)
  let h2 :
      ((p.comp (q.comp r)).comp s : HomCategory a e) =
        p.comp ((q.comp r).comp s) :=
    Path.comp_assoc p (q.comp r) s
  let h3 :
      (p.comp ((q.comp r).comp s) : HomCategory a e) =
        p.comp (q.comp (r.comp s)) :=
    congrArg (fun t : HomCategory b e => p.comp t) (Path.comp_assoc q r s)
  let h4 :
      (((p.comp q).comp r).comp s : HomCategory a e) =
        (p.comp q).comp (r.comp s) :=
    Path.comp_assoc (p.comp q) r s
  let h5 :
      ((p.comp q).comp (r.comp s) : HomCategory a e) =
        p.comp (q.comp (r.comp s)) :=
    Path.comp_assoc p q (r.comp s)
  have hRight :
      (concatWhiskerRightFunctor a d e s).map
          (eqToHom (C := HomCategory a d) (Path.comp_assoc p q r)) =
        eqToHom (C := HomCategory a e) h1 :=
    CategoryTheory.eqToHom_map (concatWhiskerRightFunctor a d e s) (Path.comp_assoc p q r)
  have hLeft :
      (concatWhiskerLeftFunctor a b e p).map
          (eqToHom (C := HomCategory b e) (Path.comp_assoc q r s)) =
        eqToHom (C := HomCategory a e) h3 :=
    CategoryTheory.eqToHom_map (concatWhiskerLeftFunctor a b e p) (Path.comp_assoc q r s)
  rw [hRight, hLeft]
  change eqToHom (C := HomCategory a e) h1 ≫
      eqToHom (C := HomCategory a e) h2 ≫ eqToHom (C := HomCategory a e) h3 =
    eqToHom (C := HomCategory a e) h4 ≫ eqToHom (C := HomCategory a e) h5
  calc
    eqToHom (C := HomCategory a e) h1 ≫
        eqToHom (C := HomCategory a e) h2 ≫ eqToHom (C := HomCategory a e) h3 =
      eqToHom (C := HomCategory a e) h1 ≫
        eqToHom (C := HomCategory a e) (h2.trans h3) :=
      congrArg (fun t => eqToHom (C := HomCategory a e) h1 ≫ t)
        (CategoryTheory.eqToHom_trans (C := HomCategory a e) h2 h3)
    _ = eqToHom (C := HomCategory a e) (h1.trans (h2.trans h3)) :=
      CategoryTheory.eqToHom_trans (C := HomCategory a e) h1 (h2.trans h3)
    _ = eqToHom (C := HomCategory a e) (h4.trans h5) := rfl
    _ = eqToHom (C := HomCategory a e) h4 ≫ eqToHom (C := HomCategory a e) h5 :=
      (CategoryTheory.eqToHom_trans (C := HomCategory a e) h4 h5).symm

/-- The triangle for the chosen empty-word unitors. The identity cap used to
construct their naturality is not replaced by an assumed identity two-cell map. -/
theorem concat_triangle (a b c : B)
    (p : HomCategory a b) (q : HomCategory b c) :
    ((concatAssociatorNatIso a b b c).app
          (p, ((Path.nil : HomCategory b b), q))).hom ≫
        (concatWhiskerLeftFunctor a b c p).map
          (((concatLeftUnitorNatIso b c).app q).hom) =
      (concatWhiskerRightFunctor a b c q).map
        (((concatRightUnitorNatIso a b).app p).hom) := by
  change
    eqToHom (C := HomCategory a c)
          (Path.comp_assoc p (Path.nil : Path b b) q) ≫
        (concatWhiskerLeftFunctor a b c p).map
          (eqToHom (C := HomCategory b c) (Path.nil_comp q)) =
      (concatWhiskerRightFunctor a b c q).map
        (eqToHom (C := HomCategory a b) (Path.comp_nil p))
  let h1 :
      ((p.comp (Path.nil : Path b b)).comp q : HomCategory a c) =
        p.comp ((Path.nil : Path b b).comp q) :=
    Path.comp_assoc p (Path.nil : Path b b) q
  let h2 :
      (p.comp ((Path.nil : Path b b).comp q) : HomCategory a c) = p.comp q :=
    congrArg (fun t : HomCategory b c => p.comp t) (Path.nil_comp q)
  let hRight :
      ((p.comp (Path.nil : Path b b)).comp q : HomCategory a c) = p.comp q :=
    congrArg (fun t : HomCategory a b => t.comp q) (Path.comp_nil p)
  have hLeftMap :
      (concatWhiskerLeftFunctor a b c p).map
          (eqToHom (C := HomCategory b c) (Path.nil_comp q)) =
        eqToHom (C := HomCategory a c) h2 :=
    CategoryTheory.eqToHom_map (concatWhiskerLeftFunctor a b c p) (Path.nil_comp q)
  have hRightMap :
      (concatWhiskerRightFunctor a b c q).map
          (eqToHom (C := HomCategory a b) (Path.comp_nil p)) =
        eqToHom (C := HomCategory a c) hRight :=
    CategoryTheory.eqToHom_map (concatWhiskerRightFunctor a b c q) (Path.comp_nil p)
  rw [hLeftMap, hRightMap]
  change eqToHom (C := HomCategory a c) h1 ≫ eqToHom (C := HomCategory a c) h2 =
    eqToHom (C := HomCategory a c) hRight
  calc
    eqToHom (C := HomCategory a c) h1 ≫ eqToHom (C := HomCategory a c) h2 =
        eqToHom (C := HomCategory a c) (h1.trans h2) :=
      CategoryTheory.eqToHom_trans (C := HomCategory a c) h1 h2
    _ = eqToHom (C := HomCategory a c) hRight := rfl

/-- The bicategory of strings of a bicategory `B`: its objects are those of `B`, its 1-cells `a ⟶ b`
are finite strings (paths) of composable 1-cells of `B`, composed by concatenation, and its 2-cells
`p ⟶ q` are the 2-cells of `B` between the evaluations of `p` and `q`. -/
@[instance_reducible]
def stringBicategory : Bicategory.{w, max u v} (Paths B) := by
  let homCats (a b : B) : Category.{w} (HomCategory (B := B) a b) :=
    inferInstanceAs (Category.{w}
      (InducedCategory
        (@Quiver.Hom B instB.toCategoryStruct.toQuiver a b)
        (@pathEval B instB a b)))
  let leftMaps (a b c : B) (p : HomCategory a b)
      {q q' : HomCategory b c} (η : q ⟶ q') :=
    (@concatWhiskerLeftFunctor B instB a b c p).map η
  let rightMaps (a b c : B) {p p' : HomCategory a b}
      (η : p ⟶ p') (q : HomCategory b c) :=
    (@concatWhiskerRightFunctor B instB a b c q).map η
  let associatorComponents (a b c d : B)
      (p : HomCategory a b) (q : HomCategory b c) (r : HomCategory c d) :=
    (@concatAssociatorNatIso B instB a b c d).app (p, (q, r))
  let leftUnitorComponents (a b : B) (p : HomCategory a b) :=
    (@concatLeftUnitorNatIso B instB a b).app p
  let rightUnitorComponents (a b : B) (p : HomCategory a b) :=
    (@concatRightUnitorNatIso B instB a b).app p
  let leftIdentityProofs (a b c : B)
      (p : HomCategory a b) (q : HomCategory b c) :=
    (@concatWhiskerLeftFunctor B instB a b c p).map_id q
  let leftCompositionProofs (a b c : B) (p : HomCategory a b)
      {q r s : HomCategory b c} (η : q ⟶ r) (θ : r ⟶ s) :=
    (@concatWhiskerLeftFunctor B instB a b c p).map_comp η θ
  let rightIdentityProofs (a b c : B)
      (p : HomCategory a b) (q : HomCategory b c) :=
    (@concatWhiskerRightFunctor B instB a b c q).map_id p
  let rightCompositionProofs (a b c : B) {p q r : HomCategory a b}
      (η : p ⟶ q) (θ : q ⟶ r) (s : HomCategory b c) :=
    (@concatWhiskerRightFunctor B instB a b c s).map_comp η θ
  exact {
    toCategoryStruct :=
      (@CategoryTheory.Paths.categoryPaths B instB.toCategoryStruct.toQuiver).toCategoryStruct
    homCategory a b := homCats (a : B) (b : B)
    whiskerLeft {a b c} p {q q'} η :=
      leftMaps (a : B) (b : B) (c : B) p η
    whiskerRight {a b c} {p p'} η q :=
      rightMaps (a : B) (b : B) (c : B) η q
    associator {a b c d} p q r :=
      associatorComponents (a : B) (b : B) (c : B) (d : B) p q r
    leftUnitor {a b} p :=
      leftUnitorComponents (a : B) (b : B) p
    rightUnitor {a b} p :=
      rightUnitorComponents (a : B) (b : B) p
    whiskerLeft_id {a b c} p q :=
      leftIdentityProofs (a : B) (b : B) (c : B) p q
    whiskerLeft_comp {a b c} p {q r s} η θ :=
      leftCompositionProofs (a : B) (b : B) (c : B) p η θ
    id_whiskerLeft {a b} {p p'} η :=
      concat_id_whiskerLeft (B := B) (a : B) (b : B) η
    comp_whiskerLeft {a b c d} p q {r r'} η :=
      concat_comp_whiskerLeft (B := B) (a : B) (b : B) (c : B) (d : B) p q η
    id_whiskerRight {a b c} p q :=
      rightIdentityProofs (a : B) (b : B) (c : B) p q
    comp_whiskerRight {a b c} {p q r} η θ s :=
      rightCompositionProofs (a : B) (b : B) (c : B) η θ s
    whiskerRight_id {a b} {p p'} η :=
      concat_whiskerRight_id (B := B) (a : B) (b : B) η
    whiskerRight_comp {a b c d} {p p'} η q r :=
      concat_whiskerRight_comp (B := B) (a : B) (b : B) (c : B) (d : B) η q r
    whisker_assoc {a b c d} p {q q'} η r :=
      concat_whisker_assoc (B := B) (a : B) (b : B) (c : B) (d : B) p η r
    whisker_exchange {a b c} {p p'} {q q'} η θ :=
      concat_whisker_exchange (B := B) (a : B) (b : B) (c : B) η θ
    pentagon {a b c d e} p q r s :=
      concat_pentagon (B := B) (a : B) (b : B) (c : B) (d : B) (e : B) p q r s
    triangle {a b c} p q :=
      concat_triangle (B := B) (a : B) (b : B) (c : B) p q
  }

/-- Strictness of this particular full bicategory value, with all six native
fields supplied by literal path equalities and the exact chosen Iso components.
This is a named proof value, not a global Strict instance. -/
theorem stringStrict : @Bicategory.Strict (Paths B) (stringBicategory (B := B)) := by
  let leftUnitorProofs (a b : B) (p : HomCategory a b) :=
    @concatLeftUnitorNatIso_app B instB a b p
  let rightUnitorProofs (a b : B) (p : HomCategory a b) :=
    @concatRightUnitorNatIso_app B instB a b p
  let associatorProofs (a b c d : B)
      (X : HomCategory a b × HomCategory b c × HomCategory c d) :=
    @concatAssociatorNatIso_app B instB a b c d X
  let : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  exact {
    id_comp {a b} p := Path.nil_comp p
    comp_id {a b} p := Path.comp_nil p
    assoc {a b c d} p q r := Path.comp_assoc p q r
    leftUnitor_eqToIso {a b} p := leftUnitorProofs (a : B) (b : B) p
    rightUnitor_eqToIso {a b} p := rightUnitorProofs (a : B) (b : B) p
    associator_eqToIso {a b c d} p q r :=
      associatorProofs (a : B) (b : B) (c : B) (d : B) (p, (q, r))
  }

/-- The left whisker of the actual value is the actual restricted functor map. -/
theorem stringBicategory_whiskerLeft (a b c : B)
    (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :
    (stringBicategory (B := B)).whiskerLeft
        (a := (a : Paths B)) (b := (b : Paths B)) (c := (c : Paths B)) p η =
      (concatWhiskerLeftFunctor a b c p).map η :=
  rfl

/-- The right whisker of the actual value retains the actual concatenation caps. -/
theorem stringBicategory_whiskerRight (a b c : B)
    {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :
    (stringBicategory (B := B)).whiskerRight
        (a := (a : Paths B)) (b := (b : Paths B)) (c := (c : Paths B)) η q =
      (concatWhiskerRightFunctor a b c q).map η :=
  rfl

/-- The actual value's associator is the literal path-associativity Iso. -/
theorem stringBicategory_associator (a b c d : B)
    (p : HomCategory a b) (q : HomCategory b c) (r : HomCategory c d) :
    (stringBicategory (B := B)).associator
        (a := (a : Paths B)) (b := (b : Paths B)) (c := (c : Paths B))
        (d := (d : Paths B)) p q r =
      eqToIso (C := HomCategory a d) (Path.comp_assoc p q r) :=
  concatAssociatorNatIso_app a b c d (p, (q, r))

/-- The actual value's left unitor is the literal empty-word equality Iso. -/
theorem stringBicategory_leftUnitor (a b : B) (p : HomCategory a b) :
    (stringBicategory (B := B)).leftUnitor
        (a := (a : Paths B)) (b := (b : Paths B)) p =
      eqToIso (C := HomCategory a b) (Path.nil_comp p) :=
  concatLeftUnitorNatIso_app a b p

/-- The actual value's right unitor is the literal right-unit path equality Iso. -/
theorem stringBicategory_rightUnitor (a b : B) (p : HomCategory a b) :
    (stringBicategory (B := B)).rightUnitor
        (a := (a : Paths B)) (b := (b : Paths B)) p =
      eqToIso (C := HomCategory a b) (Path.comp_nil p) :=
  concatRightUnitorNatIso_app a b p

end CategoryTheory.Bicategory.StrictificationHom
