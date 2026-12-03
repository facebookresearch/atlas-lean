/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementEnrichedHomMap
public import MathlibExt.AlgebraicTopology.ModelCategory.BrownSourceFunctor
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Localization of the full chosen enriched Hom bifunctor

The original fixed-object SM7 class conditions imply weak preservation of the
full V-Hom functors by the two Brown factorizations. Thus the literal bifunctor
`(X,Y) ↦ (QX ⟶[V] RY)` descends to a bifunctor on the two source localizations
with values in the weak localization of V. The comparison retains all original
Q/R maps and gives Hom comparisons for every parameter in the localization of V.

This constructs a localization-valued mapping bifunctor. A monoidal structure
on the localization of V and enriched composition or a tensor-Hom universal
property on the localization of C are additional requirements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

/-- The fixed-object trivial-fibration parts of the original SM7 condition.
These concern only original trivial (co)fibrations, not all weak Hom maps. -/
structure HomClassCompatibility where
  /-- A source trivial cofibration gives a full Hom trivial fibration at a fibrant target. -/
  source (Y : C) [IsFibrant Y] {X X' : C} (i : X ⟶ X')
      [Cofibration i] [WeakEquivalence i] :
    trivialFibrations V (eHomWhiskerRight V i Y)
  /-- A target trivial fibration gives a full Hom trivial fibration at a cofibrant source. -/
  target (X : C) [IsCofibrant X] {Y Y' : C} (p : Y ⟶ Y')
      [Fibration p] [WeakEquivalence p] :
    trivialFibrations V (eHomWhiskerLeft V X p)

/- The fibrant Brown argument is retained from the development by @toskua and Avocado. -/
omit [MonoidalCategory V] [EnrichedOrdinaryCategory V C] in
private theorem targetFunctor_weak_of_trivialFibrations
    (F : C ⥤ V)
    (hF : ∀ {X Y : C} (p : X ⟶ Y) [Fibration p] [WeakEquivalence p],
      WeakEquivalence (F.map p))
    {X Y : C} (p : X ⟶ Y) [WeakEquivalence p] [IsFibrant X] [IsFibrant Y] :
    WeakEquivalence (F.map p) := by
  let h : FibrantBrownFactorization p := Classical.choice inferInstance
  let : WeakEquivalence (F.map h.p) := hF h.p
  let : WeakEquivalence (F.map h.r) := hF h.r
  have hir : F.map h.i ≫ F.map h.r = 𝟙 (F.obj X) := by
    rw [← F.map_comp, h.i_r, F.map_id]
  let : WeakEquivalence (F.map h.i) := weakEquivalence_of_postcomp_of_fac hir
  rw [← h.fac, F.map_comp]
  infer_instance

/-- Brown's original cofibrant factorization gives full source Hom weak preservation. -/
theorem hom_source_weak (h : HomClassCompatibility (V := V) (C := C))
    {X X' : C} (f : X ⟶ X') [WeakEquivalence f]
    [IsCofibrant X] [IsCofibrant X'] (Y : C) [IsFibrant Y] :
    weakEquivalences V (eHomWhiskerRight V f Y) := by
  let : WeakEquivalence (eHomWhiskerRight V f Y) :=
    sourceFunctor_weak_of_trivialCofibrations (C := C) (D := V)
      ((eHomFunctor V C).flip.obj Y) (fun i => by
        intro hI hWi
        change WeakEquivalence (eHomWhiskerRight V i Y)
        exact (weakEquivalence_iff _).mpr (h.source Y i).2) f
  exact mem_weakEquivalences _

/-- Brown's original fibrant factorization gives full target Hom weak preservation. -/
theorem hom_target_weak (h : HomClassCompatibility (V := V) (C := C))
    (X : C) [IsCofibrant X] {Y Y' : C} (g : Y ⟶ Y') [WeakEquivalence g]
    [IsFibrant Y] [IsFibrant Y'] :
    weakEquivalences V (eHomWhiskerLeft V X g) := by
  let : WeakEquivalence (eHomWhiskerLeft V X g) :=
    targetFunctor_weak_of_trivialFibrations (C := C) (V := V)
      (eCoyoneda V X) (fun p => by
        intro hP hWp
        change WeakEquivalence (eHomWhiskerLeft V X p)
        exact (weakEquivalence_iff _).mpr (h.target X p).2) g
  exact mem_weakEquivalences _

variable (qc : CofibrantReplacementData (C := C))
  (rc : FibrantReplacementData (C := C))

/-- The literal original Q/R Hom bifunctor, followed by the weak localization of V. -/
def raw : Cᵒᵖ ⥤ C ⥤ (weakEquivalences V).Localization :=
  ReplacementEnrichedHomMap.replacementHomFunctor (V := V) qc.Q rc.R ⋙
    (whiskeringRight C V (weakEquivalences V).Localization).obj (weakEquivalences V).Q

/-- Every object is the localization of the same original full Q/R Hom object. -/
theorem raw_obj (X Y : C) :
    ((raw (V := V) qc rc).obj (op X)).obj Y =
      (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y) :=
  rfl

/-- Every source map is the original Q map under full enriched precomposition. -/
theorem raw_source {X X' : C} (f : X ⟶ X') (Y : C) :
    ((raw (V := V) qc rc).map f.op).app Y =
      (weakEquivalences V).Q.map (eHomWhiskerRight V (qc.Q.map f) (rc.R.obj Y)) :=
  rfl

/-- Every target map is the original R map under full enriched postcomposition. -/
theorem raw_target (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((raw (V := V) qc rc).obj (op X)).map g =
      (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) :=
  rfl

/-- Full source weak inversion follows from the original q and fibrancy of the chosen R value. -/
theorem source_inverts (h : HomClassCompatibility (V := V) (C := C))
    {X X' : C} (f : X ⟶ X') (hf : weakEquivalences C f) (Y : C) :
    IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerRight V (qc.Q.map f) (rc.R.obj Y))) := by
  let : IsCofibrant (qc.Q.obj X) := qc.q_cofibrant X
  let : IsCofibrant (qc.Q.obj X') := qc.q_cofibrant X'
  let : IsFibrant (rc.R.obj Y) := rc.r_fibrant Y
  let : WeakEquivalence (qc.Q.map f) :=
    (weakEquivalence_iff _).mpr (qc.q_map_weak f hf)
  exact Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
    (hom_source_weak h (qc.Q.map f) (rc.R.obj Y))

/-- Full target weak inversion follows from the original r and cofibrancy of the chosen Q value. -/
theorem target_inverts (h : HomClassCompatibility (V := V) (C := C))
    (X : C) {Y Y' : C} (g : Y ⟶ Y') (hg : weakEquivalences C g) :
    IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g))) := by
  let : IsCofibrant (qc.Q.obj X) := qc.q_cofibrant X
  let : IsFibrant (rc.R.obj Y) := rc.r_fibrant Y
  let : IsFibrant (rc.R.obj Y') := rc.r_fibrant Y'
  let : WeakEquivalence (rc.R.map g) :=
    (weakEquivalence_iff _).mpr (rc.r_map_weak g hg)
  exact Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
    (hom_target_weak h (qc.Q.obj X) (rc.R.map g))

/-- Both variable weak classes are actually inverted by the same full Q/R Hom bifunctor. -/
theorem raw_inverts (h : HomClassCompatibility (V := V) (C := C)) :
    MorphismProperty.IsInvertedBy₂ (weakEquivalences C).op (weakEquivalences C)
      (raw (V := V) qc rc) := by
  intro X Y f hf
  let : IsIso (((raw (V := V) qc rc).map f.1).app X.2) := by
    change IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerRight V (qc.Q.map f.1.unop) (rc.R.obj X.2)))
    exact source_inverts qc rc h f.1.unop hf.1 X.2
  let : IsIso (((raw (V := V) qc rc).obj Y.1).map f.2) := by
    change IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerLeft V (qc.Q.obj Y.1.unop) (rc.R.map f.2)))
    exact target_inverts qc rc h Y.1.unop f.2 hf.2
  change IsIso (((raw (V := V) qc rc).map f.1).app X.2 ≫
    ((raw (V := V) qc rc).obj Y.1).map f.2)
  infer_instance

/-- The actual localized mapping bifunctor is constructed from proved full weak inversion. -/
@[implicit_reducible]
def derived (h : HomClassCompatibility (V := V) (C := C)) :
    (weakEquivalences C).Localizationᵒᵖ ⥤ (weakEquivalences C).Localization ⥤
      (weakEquivalences V).Localization :=
  Localization.lift₂ (raw (V := V) qc rc) (raw_inverts qc rc h)
    (weakEquivalences C).Q.op (weakEquivalences C).Q

instance (h : HomClassCompatibility (V := V) (C := C)) :
    Localization.Lifting₂ (weakEquivalences C).Q.op (weakEquivalences C).Q
      (weakEquivalences C).op (weakEquivalences C) (raw (V := V) qc rc) (derived qc rc h) := by
  dsimp only [derived]
  infer_instance

/-- The bifunctor localization retains the whole original Q/R mapping bifunctor. -/
def comparison (h : HomClassCompatibility (V := V) (C := C)) :
    (((whiskeringLeft₂ (weakEquivalences V).Localization).obj
        (weakEquivalences C).Q.op).obj (weakEquivalences C).Q).obj (derived qc rc h) ≅
      raw (V := V) qc rc :=
  Localization.Lifting₂.iso (weakEquivalences C).Q.op (weakEquivalences C).Q
    (weakEquivalences C).op (weakEquivalences C) (raw (V := V) qc rc) (derived qc rc h)

/-- Each constructed comparison is an isomorphism to the same original Q/R Hom value. -/
def valueIso (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((derived qc rc h).obj (op ((weakEquivalences C).Q.obj X))).obj
        ((weakEquivalences C).Q.obj Y) ≅
      (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y) :=
  ((comparison qc rc h).app (op X)).app Y

/-- Source generator naturality has the literal original Q map and enriched precomposition. -/
theorem valueIso_source (h : HomClassCompatibility (V := V) (C := C))
    {X X' : C} (f : X ⟶ X') (Y : C) :
    ((derived qc rc h).map ((weakEquivalences C).Q.map f).op).app
        ((weakEquivalences C).Q.obj Y) ≫ (valueIso qc rc h X Y).hom =
      (valueIso qc rc h X' Y).hom ≫
        (weakEquivalences V).Q.map (eHomWhiskerRight V (qc.Q.map f) (rc.R.obj Y)) := by
  have hn := congrArg (fun t => t.app Y) ((comparison qc rc h).hom.naturality f.op)
  change ((derived qc rc h).map ((weakEquivalences C).Q.map f).op).app
      ((weakEquivalences C).Q.obj Y) ≫ (valueIso qc rc h X Y).hom =
    (valueIso qc rc h X' Y).hom ≫
      (weakEquivalences V).Q.map (eHomWhiskerRight V (qc.Q.map f) (rc.R.obj Y)) at hn
  exact hn

/-- Target generator naturality has the literal original R map and enriched postcomposition. -/
theorem valueIso_target (h : HomClassCompatibility (V := V) (C := C))
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    ((derived qc rc h).obj (op ((weakEquivalences C).Q.obj X))).map
        ((weakEquivalences C).Q.map g) ≫ (valueIso qc rc h X Y').hom =
      (valueIso qc rc h X Y).hom ≫
        (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) := by
  have hn := ((comparison qc rc h).hom.app (op X)).naturality g
  change ((derived qc rc h).obj (op ((weakEquivalences C).Q.obj X))).map
      ((weakEquivalences C).Q.map g) ≫ (valueIso qc rc h X Y').hom =
    (valueIso qc rc h X Y).hom ≫
      (weakEquivalences V).Q.map (eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map g)) at hn
  exact hn

/-- The constructed Hom comparison includes every parameter in the localization of V. -/
def parameterHomEquiv (h : HomClassCompatibility (V := V) (C := C))
    (M : (weakEquivalences V).Localization) (X Y : C) :
    (M ⟶ ((derived qc rc h).obj (op ((weakEquivalences C).Q.obj X))).obj
      ((weakEquivalences C).Q.obj Y)) ≃
        (M ⟶ (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y)) where
  toFun f := f ≫ (valueIso qc rc h X Y).hom
  invFun g := g ≫ (valueIso qc rc h X Y).inv
  left_inv f := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv g := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every parameter morphism commutes with the same actual Hom-comparison function. -/
theorem parameterHomEquiv_naturality (h : HomClassCompatibility (V := V) (C := C))
    {M M' : (weakEquivalences V).Localization} (a : M' ⟶ M) (X Y : C)
    (f : M ⟶ ((derived qc rc h).obj (op ((weakEquivalences C).Q.obj X))).obj
      ((weakEquivalences C).Q.obj Y)) :
    parameterHomEquiv qc rc h M' X Y (a ≫ f) =
      a ≫ parameterHomEquiv qc rc h M X Y f := by
  change (a ≫ f) ≫ (valueIso qc rc h X Y).hom = a ≫ f ≫ (valueIso qc rc h X Y).hom
  exact Category.assoc _ _ _

/-- The q/r full Hom map is weak at original cofibrant/fibrant endpoints, by both Brown proofs. -/
theorem replacementHomMap_weak (h : HomClassCompatibility (V := V) (C := C))
    (X Y : C) [IsCofibrant X] [IsFibrant Y] :
    weakEquivalences V (ReplacementEnrichedHomMap.homMap qc.q rc.r X Y) := by
  let : IsCofibrant (qc.Q.obj X) := qc.q_cofibrant X
  let : IsFibrant (rc.R.obj Y) := rc.r_fibrant Y
  let : WeakEquivalence (qc.q.app X) :=
    (weakEquivalence_iff _).mpr (qc.q_trivialFibration X).2
  let : WeakEquivalence (rc.r.app Y) :=
    (weakEquivalence_iff _).mpr (rc.r_trivialCofibration Y).2
  exact (weakEquivalences V).comp_mem _ _
    (hom_source_weak h (X := qc.Q.obj X) (X' := X) (qc.q.app X) Y)
    (hom_target_weak h (qc.Q.obj X) (Y := Y) (Y' := rc.R.obj Y) (rc.r.app Y))

/-- The original q/r full-map comparison becomes invertible at those actual endpoints. -/
def replacementHomMapIso (h : HomClassCompatibility (V := V) (C := C))
    (X Y : C) [IsCofibrant X] [IsFibrant Y] :
    (weakEquivalences V).Q.obj (X ⟶[V] Y) ≅
      (weakEquivalences V).Q.obj (qc.Q.obj X ⟶[V] rc.R.obj Y) := by
  let : IsIso ((weakEquivalences V).Q.map
      (ReplacementEnrichedHomMap.homMap qc.q rc.r X Y)) :=
    Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      (replacementHomMap_weak qc rc h X Y)
  exact asIso ((weakEquivalences V).Q.map
    (ReplacementEnrichedHomMap.homMap (V := V) qc.q rc.r X Y))

end HomotopicalAlgebra.ChosenEnrichedHomLocalization
