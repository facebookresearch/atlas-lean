/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenBrown
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# The derived adjunction of the original separate replacements

The supplied cofibrant and fibrant replacement records determine the
actual left and right localization functors. Quillen Brown preservation
and the cofibrant/fibrant derivability structures prove all four universal
properties. The resulting unit, counit, Hom functions and triangles retain
the original adjunction and the complete Q/q and R/r comparison maps.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory Limits MorphismProperty
open CategoryTheory.Functor

namespace HomotopicalAlgebra.ChosenReplacementDerivedAdjunction

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]

/-- Abbreviation for `(weakEquivalences C).Q`, the canonical localization functor
at the weak equivalences of `C`. -/
abbrev projection (C : Type uC) [Category.{vC} C] [ModelCategory C] := (weakEquivalences C).Q

/-- The functor `q.Q ⋙ L ⋙ projection D` from `C` to the localization of `D`. -/
abbrev leftRaw (q : CofibrantReplacementData (C := C)) : C ⥤ (weakEquivalences D).Localization :=
  q.Q ⋙ L ⋙ projection D

/-- The functor `r.R ⋙ R ⋙ projection C` from `D` to the localization of `C`. -/
abbrev rightRaw (r : FibrantReplacementData (C := D)) : D ⥤ (weakEquivalences C).Localization :=
  r.R ⋙ R ⋙ projection C

include adj in
/-- Actual Quillen Brown preservation inverts every original weak arrow after Q. -/
theorem leftRaw_inverts (q : CofibrantReplacementData (C := C)) :
    (weakEquivalences C).IsInvertedBy (leftRaw (L := L) q) := by
  intro X Y f hf
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsCofibrant (q.Q.obj Y) := q.q_cofibrant Y
  let : WeakEquivalence (q.Q.map f) := (weakEquivalence_iff _).mpr (q.q_map_weak f hf)
  let : WeakEquivalence (L.map (q.Q.map f)) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := adj) _
  exact Localization.inverts (projection D) (weakEquivalences D) _ (mem_weakEquivalences _)

include adj in
/-- Actual right Quillen Brown preservation inverts the original R-image of every weak arrow. -/
theorem rightRaw_inverts (r : FibrantReplacementData (C := D)) :
    (weakEquivalences D).IsInvertedBy (rightRaw (R := R) r) := by
  intro X Y f hf
  let : IsFibrant (r.R.obj X) := r.r_fibrant X
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : WeakEquivalence (r.R.map f) := (weakEquivalence_iff _).mpr (r.r_map_weak f hf)
  let : WeakEquivalence (R.map (r.R.map f)) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant (adj := adj) _
  exact Localization.inverts (projection C) (weakEquivalences C) _ (mem_weakEquivalences _)

/-- The left derived functor obtained by lifting `q.Q ⋙ L ⋙ projection D`
through `projection C`. -/
def left (q : CofibrantReplacementData (C := C)) :
    (weakEquivalences C).Localization ⥤ (weakEquivalences D).Localization :=
  Localization.Construction.lift (leftRaw (L := L) q) (leftRaw_inverts adj q)

/-- The right derived functor obtained by lifting `r.R ⋙ R ⋙ projection C`
through `projection D`. -/
def right (r : FibrantReplacementData (C := D)) :
    (weakEquivalences D).Localization ⥤ (weakEquivalences C).Localization :=
  Localization.Construction.lift (rightRaw (R := R) r) (rightRaw_inverts adj r)

/-- Projection keeps the entire original Q and left functor. -/
theorem left_projection (q : CofibrantReplacementData (C := C)) :
    projection C ⋙ left adj q = leftRaw (L := L) q :=
  Localization.Construction.fac _ _

/-- Projection keeps the entire original R and right functor. -/
theorem right_projection (r : FibrantReplacementData (C := D)) :
    projection D ⋙ right adj r = rightRaw (R := R) r :=
  Localization.Construction.fac _ _

/-- The literal original represented-map function is preserved by the left derived functor. -/
theorem left_map (q : CofibrantReplacementData (C := C)) {X Y : C} (f : X ⟶ Y) :
    (left adj q).map ((projection C).map f) = (projection D).map (L.map (q.Q.map f)) :=
  Functor.congr_hom (left_projection adj q) f

/-- The literal original R-map and right-functor map survive the localization. -/
theorem right_map (r : FibrantReplacementData (C := D)) {X Y : D} (f : X ⟶ Y) :
    (right adj r).map ((projection D).map f) = (projection C).map (R.map (r.R.map f)) :=
  Functor.congr_hom (right_projection adj r) f

/-- The whole chosen left comparison has the original replacement counit. -/
def leftComparison (q : CofibrantReplacementData (C := C)) :
    projection C ⋙ left adj q ⟶ L ⋙ projection D :=
  (eqToIso (left_projection adj q)).hom ≫ whiskerRight q.q (L ⋙ projection D) ≫
    (Functor.leftUnitor (L ⋙ projection D)).hom

/-- The whole chosen right comparison has the original replacement unit. -/
def rightComparison (r : FibrantReplacementData (C := D)) :
    R ⋙ projection C ⟶ projection D ⋙ right adj r :=
  (Functor.leftUnitor (R ⋙ projection C)).inv ≫ whiskerRight r.r (R ⋙ projection C) ≫
    (eqToIso (right_projection adj r)).inv

/-- Every left comparison component is the original left image of the original q map. -/
theorem leftComparison_app (q : CofibrantReplacementData (C := C)) (X : C) :
    (leftComparison adj q).app X = (projection D).map (L.map (q.q.app X)) := by
  simp only [leftComparison, NatTrans.comp_app, eqToIso.hom, eqToHom_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app]
  change eqToHom rfl ≫ (projection D).map (L.map (q.q.app X)) = _
  exact Category.id_comp _

/-- Every right comparison component is the original right image of r. -/
theorem rightComparison_app (r : FibrantReplacementData (C := D)) (Y : D) :
    (rightComparison adj r).app Y = (projection C).map (R.map (r.r.app Y)) := by
  simp only [rightComparison, NatTrans.comp_app, Functor.leftUnitor_inv_app, Category.id_comp,
    Functor.whiskerRight_app, eqToIso.inv, eqToHom_app]
  change (projection C).map (R.map (r.r.app Y)) ≫ eqToHom rfl = _
  exact Category.comp_id _

include adj in
/-- The original left functor is derivable on the genuine cofibrant subcategory. -/
theorem leftSourceDerives : (CofibrantObject.localizerMorphism C).Derives (L ⋙ projection D) := by
  intro X Y f hf
  let : WeakEquivalence f.hom := by
    rw [← weakEquivalence_iff_of_objectProperty, weakEquivalence_iff]
    exact hf
  let : WeakEquivalence (L.map f.hom) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := adj) _
  exact Localization.inverts (projection D) (weakEquivalences D) (L.map f.hom)
    (mem_weakEquivalences (L.map f.hom))

include adj in
/-- The original right functor is derivable on the genuine fibrant subcategory. -/
theorem rightSourceDerives : (FibrantObject.localizerMorphism D).Derives (R ⋙ projection C) := by
  intro X Y f hf
  let : WeakEquivalence f.hom := by
    rw [← weakEquivalence_iff_of_objectProperty, weakEquivalence_iff]
    exact hf
  let : WeakEquivalence (R.map f.hom) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant (adj := adj) _
  exact Localization.inverts (projection C) (weakEquivalences C) (R.map f.hom)
    (mem_weakEquivalences (R.map f.hom))

/-- The chosen left comparison is invertible at every actual cofibrant object. -/
theorem leftComparison_isIso (q : CofibrantReplacementData (C := C))
    (X : C) [IsCofibrant X] : IsIso ((leftComparison adj q).app X) := by
  rw [leftComparison_app]
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsCofibrant ((𝟭 C).obj X) := inferInstanceAs (IsCofibrant X)
  let : WeakEquivalence (q.q.app X) := (weakEquivalence_iff _).mpr (q.q_trivialFibration X).2
  let : WeakEquivalence (L.map (q.q.app X)) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_cofibrant (adj := adj) _
  exact Localization.inverts (projection D) (weakEquivalences D) _ (mem_weakEquivalences _)

/-- The chosen right comparison is invertible at every original fibrant object. -/
theorem rightComparison_isIso (r : FibrantReplacementData (C := D))
    (Y : D) [IsFibrant Y] : IsIso ((rightComparison adj r).app Y) := by
  rw [rightComparison_app]
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : IsFibrant ((𝟭 D).obj Y) := inferInstanceAs (IsFibrant Y)
  let : WeakEquivalence (r.r.app Y) := (weakEquivalence_iff _).mpr (r.r_trivialCofibration Y).2
  let : WeakEquivalence (R.map (r.r.app Y)) :=
    Adjunction.IsQuillenAdjunction.map_weakEquivalence_of_fibrant (adj := adj) _
  exact Localization.inverts (projection C) (weakEquivalences C) _ (mem_weakEquivalences _)

/-- The full left universal property follows from the actual source derivability structure. -/
theorem leftIsDerived (q : CofibrantReplacementData (C := C)) :
    (left adj q).IsLeftDerivedFunctor (leftComparison adj q) (weakEquivalences C) :=
  (leftSourceDerives adj).isLeftDerivedFunctor_of_isIso _ (fun X => leftComparison_isIso adj q
      X.obj)

/-- The full right universal property is constructed from the actual fibrant derivability
structure. -/
theorem rightIsDerived (r : FibrantReplacementData (C := D)) :
    (right adj r).IsRightDerivedFunctor (rightComparison adj r) (weakEquivalences D) :=
  (rightSourceDerives adj).isRightDerivedFunctor_of_isIso _ (fun Y => rightComparison_isIso adj r
      Y.obj)

section Postcomposition

variable {E : Type uE} [Category.{vE} E]

/-- Every postcomposition retains the actual chosen left derived comparison and its universal
property. -/
theorem leftPostcomposeIsDerived (q : CofibrantReplacementData (C := C))
    (H : (weakEquivalences D).Localization ⥤ E) :
    (left adj q ⋙ H).IsLeftDerivedFunctor
      ((Functor.associator (projection C) (left adj q) H).inv ≫ whiskerRight (leftComparison adj
          q) H)
      (weakEquivalences C) := by
  have h : (CofibrantObject.localizerMorphism C).Derives ((L ⋙ projection D) ⋙ H) := by
    intro X Y f hf
    let : IsIso ((projection D).map (L.map f.hom)) :=
      leftSourceDerives adj f hf
    change IsIso (H.map ((projection D).map (L.map f.hom)))
    infer_instance
  apply h.isLeftDerivedFunctor_of_isIso
  intro X
  let : IsIso ((leftComparison adj q).app X.obj) := leftComparison_isIso adj q X.obj
  change IsIso (𝟙 _ ≫ H.map ((leftComparison adj q).app X.obj))
  infer_instance

/-- Every postcomposition keeps the same original right comparison and all its universal maps. -/
theorem rightPostcomposeIsDerived (r : FibrantReplacementData (C := D))
    (H : (weakEquivalences C).Localization ⥤ E) :
    (right adj r ⋙ H).IsRightDerivedFunctor
      (whiskerRight (rightComparison adj r) H ≫
        (Functor.associator (projection D) (right adj r) H).hom) (weakEquivalences D) := by
  have h : (FibrantObject.localizerMorphism D).Derives ((R ⋙ projection C) ⋙ H) := by
    intro X Y f hf
    let : IsIso ((projection C).map (R.map f.hom)) :=
      rightSourceDerives adj f hf
    change IsIso (H.map ((projection C).map (R.map f.hom)))
    infer_instance
  apply h.isRightDerivedFunctor_of_isIso
  intro Y
  let : IsIso ((rightComparison adj r).app Y.obj) := rightComparison_isIso adj r Y.obj
  change IsIso (H.map ((rightComparison adj r).app Y.obj) ≫ 𝟙 _)
  infer_instance

end Postcomposition

variable (q : CofibrantReplacementData (C := C))
  (r : FibrantReplacementData (C := D))

/-- The adjunction `left adj q ⊣ right adj r` obtained from `adj` by `Adjunction.derived`
using the comparisons induced by the chosen replacement counit `q.q` and unit `r.r`. -/
def chosenAdjunction : left adj q ⊣ right adj r := by
  let : (left adj q).IsLeftDerivedFunctor (leftComparison adj q)
      (weakEquivalences C) := leftIsDerived adj q
  let : (right adj r).IsRightDerivedFunctor (rightComparison adj r)
      (weakEquivalences D) := rightIsDerived adj r
  let : (left adj q ⋙ right adj r).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight (leftComparison adj q) (right adj r))
      (weakEquivalences C) := leftPostcomposeIsDerived adj q (right adj r)
  let : (right adj r ⋙ left adj q).IsRightDerivedFunctor
      (whiskerRight (rightComparison adj r) (left adj q) ≫ (Functor.associator _ _ _).hom)
      (weakEquivalences D) := rightPostcomposeIsDerived adj r (left adj q)
  exact adj.derived (weakEquivalences C) (weakEquivalences D)
    (leftComparison adj q) (rightComparison adj r)

/-- The unit comparison retains the original source unit on every original object. -/
theorem unit_fac (X : C) :
    (chosenAdjunction adj q r).unit.app ((projection C).obj X) ≫
        (right adj r).map ((leftComparison adj q).app X) =
      (projection C).map (adj.unit.app X) ≫ (rightComparison adj r).app (L.obj X) := by
  let : (left adj q ⋙ right adj r).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight (leftComparison adj q) (right adj r))
      (weakEquivalences C) := leftPostcomposeIsDerived adj q (right adj r)
  exact adj.derivedη_fac_app (weakEquivalences C)
    (leftComparison adj q) (rightComparison adj r) X

/-- The counit comparison retains the original target counit on every original object. -/
theorem counit_fac (Y : D) :
    (left adj q).map ((rightComparison adj r).app Y) ≫
        (chosenAdjunction adj q r).counit.app ((projection D).obj Y) =
      (leftComparison adj q).app (R.obj Y) ≫ (projection D).map (adj.counit.app Y) := by
  let : (right adj r ⋙ left adj q).IsRightDerivedFunctor
      (whiskerRight (rightComparison adj r) (left adj q) ≫ (Functor.associator _ _ _).hom)
      (weakEquivalences D) := rightPostcomposeIsDerived adj r (left adj q)
  exact adj.derivedε_fac_app (weakEquivalences D)
    (leftComparison adj q) (rightComparison adj r) Y

/-- The complete unit equation reads back both original replacement and adjunction maps. -/
theorem unit_original_word (X : C) :
    (chosenAdjunction adj q r).unit.app ((projection C).obj X) ≫
        (right adj r).map ((projection D).map (L.map (q.q.app X))) =
      (projection C).map (adj.unit.app X ≫ R.map (r.r.app (L.obj X))) := by
  let X' := (projection C).obj X
  let LX := (projection D).obj (L.obj X)
  let eta := (chosenAdjunction adj q r).unit.app X'
  have ha : (leftComparison adj q).app X =
      (projection D).map (L.map (q.q.app X)) := leftComparison_app adj q X
  have hb : (rightComparison adj r).app (L.obj X) =
      (projection C).map (R.map (r.r.app (L.obj X))) := rightComparison_app adj r (L.obj X)
  let a : X' ⟶ (right adj r).obj LX :=
    eta ≫ (right adj r).map ((leftComparison adj q).app X)
  let b : X' ⟶ (right adj r).obj LX :=
    (projection C).map (adj.unit.app X) ≫ (rightComparison adj r).app (L.obj X)
  let c : X' ⟶ (right adj r).obj LX :=
    (projection C).map (adj.unit.app X) ≫ (projection C).map (R.map (r.r.app (L.obj X)))
  have h₀ : eta ≫ (right adj r).map ((projection D).map (L.map (q.q.app X))) = a :=
    (congrArg (fun k : (left adj q).obj X' ⟶ LX => eta ≫ (right adj r).map k) ha).symm
  have h₁ : a = b := unit_fac adj q r X
  have h₂ : b = c :=
    congrArg (fun k : (projection C).obj (R.obj (L.obj X)) ⟶ (right adj r).obj LX =>
      (projection C).map (adj.unit.app X) ≫ k) hb
  have h₃ : c = (projection C).map (adj.unit.app X ≫ R.map (r.r.app (L.obj X))) :=
    ((projection C).map_comp _ _).symm
  exact h₀.trans (h₁.trans (h₂.trans h₃))

/-- The complete counit equation retains the same Q insertion and original counit. -/
theorem counit_original_word (Y : D) :
    (left adj q).map ((projection C).map (R.map (r.r.app Y))) ≫
        (chosenAdjunction adj q r).counit.app ((projection D).obj Y) =
      (projection D).map (L.map (q.q.app (R.obj Y)) ≫ adj.counit.app Y) := by
  let Y' := (projection D).obj Y
  let RY := (projection C).obj (R.obj Y)
  let epsilon := (chosenAdjunction adj q r).counit.app Y'
  have hb : (rightComparison adj r).app Y =
      (projection C).map (R.map (r.r.app Y)) := rightComparison_app adj r Y
  have ha : (leftComparison adj q).app (R.obj Y) =
      (projection D).map (L.map (q.q.app (R.obj Y))) := leftComparison_app adj q (R.obj Y)
  let a : (left adj q).obj RY ⟶ Y' :=
    (left adj q).map ((rightComparison adj r).app Y) ≫ epsilon
  let b : (left adj q).obj RY ⟶ Y' :=
    (leftComparison adj q).app (R.obj Y) ≫ (projection D).map (adj.counit.app Y)
  let c : (left adj q).obj RY ⟶ Y' :=
    (projection D).map (L.map (q.q.app (R.obj Y))) ≫ (projection D).map (adj.counit.app Y)
  have h₀ : (left adj q).map ((projection C).map (R.map (r.r.app Y))) ≫ epsilon = a :=
    (congrArg (fun k : RY ⟶ (right adj r).obj Y' => (left adj q).map k ≫ epsilon) hb).symm
  have h₁ : a = b := counit_fac adj q r Y
  have h₂ : b = c :=
    congrArg (fun k : (left adj q).obj RY ⟶ (projection D).obj (L.obj (R.obj Y)) =>
      k ≫ (projection D).map (adj.counit.app Y)) ha
  have h₃ : c = (projection D).map (L.map (q.q.app (R.obj Y)) ≫ adj.counit.app Y) :=
    ((projection D).map_comp _ _).symm
  exact h₀.trans (h₁.trans (h₂.trans h₃))

/-- The original derived unit is natural on every localization morphism. -/
theorem unit_naturality
    {X Y : (weakEquivalences C).Localization} (f : X ⟶ Y) :
    f ≫ (chosenAdjunction adj q r).unit.app Y =
      (chosenAdjunction adj q r).unit.app X ≫ (right adj r).map ((left adj q).map f) :=
  (chosenAdjunction adj q r).unit.naturality f

/-- The original derived counit is natural on every localization morphism. -/
theorem counit_naturality
    {X Y : (weakEquivalences D).Localization} (f : X ⟶ Y) :
    (left adj q).map ((right adj r).map f) ≫ (chosenAdjunction adj q r).counit.app Y =
      (chosenAdjunction adj q r).counit.app X ≫ f :=
  (chosenAdjunction adj q r).counit.naturality f

/-- The first full triangle uses the same actual unit and counit. -/
theorem left_triangle (X : (weakEquivalences C).Localization) :
    (left adj q).map ((chosenAdjunction adj q r).unit.app X) ≫
        (chosenAdjunction adj q r).counit.app ((left adj q).obj X) =
      𝟙 ((left adj q).obj X) :=
  (chosenAdjunction adj q r).left_triangle_components X

/-- The second full triangle retains the actual chosen right-derived functor. -/
theorem right_triangle (Y : (weakEquivalences D).Localization) :
    (chosenAdjunction adj q r).unit.app ((right adj r).obj Y) ≫
        (right adj r).map ((chosenAdjunction adj q r).counit.app Y) =
      𝟙 ((right adj r).obj Y) :=
  (chosenAdjunction adj q r).right_triangle_components Y

/-- The constructed adjunction gives the full Hom equivalence on both localization objects. -/
abbrev homEquiv (X : (weakEquivalences C).Localization)
    (Y : (weakEquivalences D).Localization) :
    ((left adj q).obj X ⟶ Y) ≃ (X ⟶ (right adj r).obj Y) :=
  (chosenAdjunction adj q r).homEquiv X Y

/-- Every original represented adjunct retains both original comparison transformations. -/
theorem homEquiv_source_map (X : C) (Y : D) (f : L.obj X ⟶ Y) :
    homEquiv adj q r ((projection C).obj X) ((projection D).obj Y)
        ((leftComparison adj q).app X ≫ (projection D).map f) =
      (projection C).map (adj.homEquiv X Y f) ≫ (rightComparison adj r).app Y := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, unit_fac, Category.assoc]
  have hn : (projection C).map (R.map f) ≫ (rightComparison adj r).app Y =
      (rightComparison adj r).app (L.obj X) ≫ (right adj r).map ((projection D).map f) :=
    (rightComparison adj r).naturality f
  change (projection C).map (adj.unit.app X) ≫
    ((rightComparison adj r).app (L.obj X) ≫ (right adj r).map ((projection D).map f)) = _
  rw [← hn, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- The inverse original adjunct is the inverse of the same complete derived Hom function. -/
theorem homEquiv_source_map_symm (X : C) (Y : D) (g : X ⟶ R.obj Y) :
    (homEquiv adj q r ((projection C).obj X) ((projection D).obj Y)).symm
        ((projection C).map g ≫ (rightComparison adj r).app Y) =
      (leftComparison adj q).app X ≫ (projection D).map ((adj.homEquiv X Y).symm g) := by
  apply (homEquiv adj q r ((projection C).obj X) ((projection D).obj Y)).injective
  rw [Equiv.apply_symm_apply, homEquiv_source_map, Equiv.apply_symm_apply]

end HomotopicalAlgebra.ChosenReplacementDerivedAdjunction
