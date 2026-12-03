/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Enriched Hom maps induced by chosen replacement maps

The natural maps `q : Q ⟶ 𝟭 C` and `r : 𝟭 C ⟶ R` induce a morphism of
the entire Hom objects, from `X ⟶[V] Y` to `Q.obj X ⟶[V] R.obj Y`.
It is natural in both ordinary object variables and in every parameter object
of V. Its tensor-unit component is the ordinary word `q_X ≫ h ≫ r_Y`.

The enrichment on C is part of the source structure. No enrichment on its
localization or enriched derived adjunction is inferred from an ordinary Hom
equivalence. The final specialization retains independent cofibrant and
fibrant replacement records and their unchanged maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory Opposite

namespace HomotopicalAlgebra.ReplacementEnrichedHomMap

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  {C : Type uC} [Category.{vC} C] [EnrichedOrdinaryCategory V C]

/-- Precomposition acts on a tensor-unit generalized element by ordinary composition. -/
theorem element_whiskerRight {X X' Y : C} (f : X ⟶ X') (h : X' ⟶ Y) :
    eHomEquiv V h ≫ eHomWhiskerRight V f Y = eHomEquiv V (f ≫ h) := by
  rw [eHomEquiv_comp]
  dsimp only [eHomWhiskerRight]
  rw [leftUnitor_inv_comp_tensorHom_assoc]

/-- Postcomposition acts on a tensor-unit generalized element by ordinary composition. -/
theorem element_whiskerLeft {X Y Y' : C} (h : X ⟶ Y) (g : Y ⟶ Y') :
    eHomEquiv V h ≫ eHomWhiskerLeft V X g = eHomEquiv V (h ≫ g) := by
  rw [eHomEquiv_comp]
  dsimp only [eHomWhiskerLeft]
  rw [← rightUnitor_inv_comp_tensorHom_assoc, ← unitors_inv_equal]

variable {Q R : C ⥤ C} (q : Q ⟶ 𝟭 C) (r : 𝟭 C ⟶ R)

/-- The full V-morphism induced by the two chosen natural replacement maps. -/
def homMap (X Y : C) : (X ⟶[V] Y) ⟶ (Q.obj X ⟶[V] R.obj Y) :=
  eHomWhiskerRight V (q.app X) Y ≫ eHomWhiskerLeft V (Q.obj X) (r.app Y)

/-- Source naturality retains the Q map and the full enriched Hom objects. -/
theorem homMap_source {X X' : C} (f : X ⟶ X') (Y : C) :
    eHomWhiskerRight V f Y ≫ homMap q r X Y =
      homMap q r X' Y ≫ eHomWhiskerRight V (Q.map f) (R.obj Y) := by
  have hId : (𝟭 C).map f = f := rfl
  have hq := q.naturality f
  rw [hId] at hq
  change eHomWhiskerRight V f Y ≫ eHomWhiskerRight V (q.app X) Y ≫
      eHomWhiskerLeft V (Q.obj X) (r.app Y) =
    (eHomWhiskerRight V (q.app X') Y ≫
      eHomWhiskerLeft V (Q.obj X') (r.app Y)) ≫
        eHomWhiskerRight V (Q.map f) (R.obj Y)
  calc
    _ = eHomWhiskerRight V (q.app X ≫ f) Y ≫
        eHomWhiskerLeft V (Q.obj X) (r.app Y) := by
      rw [eHomWhiskerRight_comp]
      simp only [Category.assoc]
    _ = eHomWhiskerRight V (Q.map f ≫ q.app X') Y ≫
        eHomWhiskerLeft V (Q.obj X) (r.app Y) := by rw [hq]
    _ = eHomWhiskerRight V (q.app X') Y ≫
        eHomWhiskerRight V (Q.map f) Y ≫
          eHomWhiskerLeft V (Q.obj X) (r.app Y) := by
      rw [eHomWhiskerRight_comp]
      simp only [Category.assoc]
    _ = _ := by
      have he := eHom_whisker_exchange V (Q.map f) (r.app Y)
      simpa only [Category.assoc, Functor.id_obj] using
        congrArg (fun k => eHomWhiskerRight V (q.app X') Y ≫ k) he.symm

/-- Target naturality retains the R map and the full enriched Hom objects. -/
theorem homMap_target (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    eHomWhiskerLeft V X g ≫ homMap q r X Y' =
      homMap q r X Y ≫ eHomWhiskerLeft V (Q.obj X) (R.map g) := by
  have hId : (𝟭 C).map g = g := rfl
  have hr := r.naturality g
  rw [hId] at hr
  change eHomWhiskerLeft V X g ≫ eHomWhiskerRight V (q.app X) Y' ≫
      eHomWhiskerLeft V (Q.obj X) (r.app Y') =
    (eHomWhiskerRight V (q.app X) Y ≫
      eHomWhiskerLeft V (Q.obj X) (r.app Y)) ≫
        eHomWhiskerLeft V (Q.obj X) (R.map g)
  calc
    _ = eHomWhiskerRight V (q.app X) Y ≫ eHomWhiskerLeft V (Q.obj X) g ≫
        eHomWhiskerLeft V (Q.obj X) (r.app Y') := by
      rw [← Category.assoc, eHom_whisker_exchange, Category.assoc]
    _ = eHomWhiskerRight V (q.app X) Y ≫
        eHomWhiskerLeft V (Q.obj X) (g ≫ r.app Y') := by
      rw [eHomWhiskerLeft_comp]
    _ = eHomWhiskerRight V (q.app X) Y ≫
        eHomWhiskerLeft V (Q.obj X) (r.app Y ≫ R.map g) := by rw [hr]
    _ = _ := by
      rw [eHomWhiskerLeft_comp]
      simp only [Category.assoc]

/-- The replacement Hom bifunctor is formed from the original Q and R functors. -/
def replacementHomFunctor (Q R : C ⥤ C) : Cᵒᵖ ⥤ C ⥤ V :=
  Q.op ⋙ eHomFunctor V C ⋙ (Functor.whiskeringLeft C C V).obj R

/-- The full replacement Hom map is a natural transformation of bifunctors. -/
def homNatTrans : eHomFunctor V C ⟶ replacementHomFunctor (V := V) Q R where
  app X :=
    { app Y := homMap q r X.unop Y
      naturality Y Y' g := by
        change eHomWhiskerLeft V X.unop g ≫ homMap q r X.unop Y' =
          homMap q r X.unop Y ≫ eHomWhiskerLeft V (Q.obj X.unop) (R.map g)
        exact homMap_target q r X.unop g }
  naturality X X' f := by
    ext Y
    change eHomWhiskerRight V f.unop Y ≫ homMap q r X'.unop Y =
      homMap q r X.unop Y ≫ eHomWhiskerRight V (Q.map f.unop) (R.obj Y)
    exact homMap_source q r f.unop Y

/-- The component of the bifunctor transformation is the unchanged full Hom map. -/
theorem homNatTrans_app (X Y : C) :
    ((homNatTrans (V := V) q r).app (op X)).app Y = homMap q r X Y :=
  rfl

/-- Every parameter-shaped generalized element is sent by the same full V-morphism. -/
def parameterMap {M : V} {X Y : C} (h : M ⟶ (X ⟶[V] Y)) :
    M ⟶ (Q.obj X ⟶[V] R.obj Y) :=
  h ≫ homMap q r X Y

/-- Parameter naturality holds for every V-morphism, without a separator. -/
theorem parameterMap_naturality {M M' : V} (f : M' ⟶ M) {X Y : C}
    (h : M ⟶ (X ⟶[V] Y)) :
    f ≫ parameterMap q r h = parameterMap q r (f ≫ h) := by
  simp only [parameterMap, Category.assoc]

/-- The tensor-unit component is exactly the ordinary q/Hom/r word. -/
theorem homMap_element {X Y : C} (h : X ⟶ Y) :
    eHomEquiv V h ≫ homMap q r X Y = eHomEquiv V (q.app X ≫ h ≫ r.app Y) := by
  change eHomEquiv V h ≫ eHomWhiskerRight V (q.app X) Y ≫
      eHomWhiskerLeft V (Q.obj X) (r.app Y) = _
  rw [← Category.assoc, element_whiskerRight, element_whiskerLeft]
  simp only [Category.assoc]

section Replacements

variable [ModelCategory C]
  (qc : CofibrantReplacementData (C := C))
  (rc : FibrantReplacementData (C := C))

/-- Specialization to independent strong replacement records changes no field or map. -/
def chosenHomNatTrans : eHomFunctor V C ⟶ replacementHomFunctor (V := V) qc.Q rc.R :=
  homNatTrans (V := V) qc.q rc.r

/-- The chosen component retains precisely the original replacement counit and unit. -/
theorem chosenHomNatTrans_app (X Y : C) :
    ((chosenHomNatTrans (V := V) qc rc).app (op X)).app Y =
      eHomWhiskerRight V (qc.q.app X) Y ≫
        eHomWhiskerLeft V (qc.Q.obj X) (rc.r.app Y) :=
  rfl

end Replacements

end HomotopicalAlgebra.ReplacementEnrichedHomMap
