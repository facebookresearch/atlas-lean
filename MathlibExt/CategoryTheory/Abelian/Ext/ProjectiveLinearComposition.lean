/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCocycleNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison

/-!
# Composition on the existing linear projective Ext model

The existing projective linear comparison sends a closed resolution map
to native extMk. Its native integer cocycle representative can therefore
be composed through an actual middle-resolution lift.

The same comparison transports that composition to the homology of the
existing linear Yoneda complexes as a bilinear map. The construction
uses ordinary composable Ext classes, not tensor diagonals or external
cup products. The scalar, object and morphism universes are independent;
the small-Ext choice here matches the existing linear comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian

universe r v u

namespace CategoryTheory.ProjectiveResolution

variable (R : Type r) [Ring R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{v} C]
  {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {a b c : ℕ}

/-- The existing kernel element has its native integer Hom-complex cocycle representative. -/
def linearCocycleRepresentation
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker) :
    Cocycle P.cochainComplex ((singleFunctor C 0).obj Y) (a : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-a) a rfl).hom ≫ f.val)
    (by simp) (-(a + 1)) (by omega) (by
      simp [P.cochainComplex_d _ _ _ _ rfl rfl, Category.assoc,
        P.linearYonedaCocycle_closed R Y a f])

/-- The representative comparison is the existing linear-cocycle Ext projection. -/
@[simp]
theorem fromCocycle_linearCocycleRepresentation
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker) :
    P.fromCocycle (P.linearCocycleRepresentation R f) =
      P.linearYonedaCocyclesToExt R Y a f := by
  rw [linearCocycleRepresentation, P.fromCocycle_toSingleMk]
  rfl

/-- Compose two elements of the existing closed linear Yoneda complexes through a genuine lift. -/
def linearCocycleProduct
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker)
    (g : (((Q.linearYonedaComplex R Z).sc b).g.hom).ker) (h : a + b = c) : Ext X Z c :=
  P.productOfCocycles Q (P.linearCocycleRepresentation R f)
    (Q.linearCocycleRepresentation R g) h

/-- The positive linear-cocycle product agrees with native Yoneda composition. -/
theorem linearCocycleProduct_eq_native
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker)
    (g : (((Q.linearYonedaComplex R Z).sc b).g.hom).ker) (h : a + b = c) :
    P.linearCocycleProduct R Q f g h =
      (P.linearYonedaCocyclesToExt R Y a f).comp (Q.linearYonedaCocyclesToExt R Z b g) h := by
  rw [linearCocycleProduct, productOfCocycles_eq_comp,
    fromCocycle_linearCocycleRepresentation, fromCocycle_linearCocycleRepresentation]

/-- A kernel element defines its actual class in the existing linear Yoneda homology. -/
def linearCocycleClass
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker) :
    (P.linearYonedaComplex R Y).homology a :=
  ((P.linearYonedaHomologyDataExt R Y a).cyclesIso.inv ≫
    (P.linearYonedaComplex R Y).homologyπ a).hom f

/-- The existing homology comparison evaluates this actual class at the native Ext projection. -/
@[simp]
theorem linearHomologyIsoExt_cocycleClass
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker) :
    (P.linearYonedaHomologyIsoExt R Y a).hom.hom (P.linearCocycleClass R f) =
      P.linearYonedaCocyclesToExt R Y a f := by
  have h := ConcreteCategory.congr_hom (P.linearYonedaHomologyIsoExt_cycles R Y a) f
  simpa only [linearCocycleClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom] using h

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.ProjectiveResolution

variable (R : Type r) [CommRing R]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{v} C]
  {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {a b c : ℕ}

/-- Native composition transported to the homology of the existing projective Hom complexes. -/
def linearHomologyProduct (a b c : ℕ) (h : a + b = c) :
    (P.linearYonedaComplex R Y).homology a →ₗ[R]
      (Q.linearYonedaComplex R Z).homology b →ₗ[R]
        (P.linearYonedaComplex R Z).homology c := by
  let eP := (P.linearYonedaHomologyIsoExt R Y a).hom.hom
  let eQ := (Q.linearYonedaHomologyIsoExt R Z b).hom.hom
  let eZ := (P.linearYonedaHomologyIsoExt R Z c).inv.hom
  let B := Ext.bilinearCompOfLinear R X Y Z a b c h
  exact
    { toFun x := eZ.comp ((B (eP x)).comp eQ)
      map_add' x y := by
        ext z
        simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
      map_smul' r x := by
        ext z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply] }

/-- The transported product has the actual native composition value under the
existing comparison. -/
theorem linearHomologyProduct_toExt (h : a + b = c)
    (x : (P.linearYonedaComplex R Y).homology a)
    (y : (Q.linearYonedaComplex R Z).homology b) :
    (P.linearYonedaHomologyIsoExt R Z c).hom.hom (P.linearHomologyProduct R Q a b c h x y) =
      ((P.linearYonedaHomologyIsoExt R Y a).hom.hom x).comp
        ((Q.linearYonedaHomologyIsoExt R Z b).hom.hom y) h := by
  exact ModuleCat.hom_inv_apply (P.linearYonedaHomologyIsoExt R Z c) _

/-- The actual homology product of two cocycle classes computes the earlier native lift product. -/
theorem linearHomologyProduct_cocycles
    (f : (((P.linearYonedaComplex R Y).sc a).g.hom).ker)
    (g : (((Q.linearYonedaComplex R Z).sc b).g.hom).ker) (h : a + b = c) :
    (P.linearYonedaHomologyIsoExt R Z c).hom.hom
      (P.linearHomologyProduct R Q a b c h (P.linearCocycleClass R f) (Q.linearCocycleClass R g)) =
        P.linearCocycleProduct R Q f g h := by
  rw [linearHomologyProduct_toExt, linearHomologyIsoExt_cocycleClass,
    linearHomologyIsoExt_cocycleClass, linearCocycleProduct_eq_native]

/-- The transported homology product is computed by the actual resolution cohomology lifts. -/
theorem linearHomologyProduct_eq_computedProduct (h : a + b = c)
    (x : (P.linearYonedaComplex R Y).homology a)
    (y : (Q.linearYonedaComplex R Z).homology b) :
    (P.linearYonedaHomologyIsoExt R Z c).hom.hom (P.linearHomologyProduct R Q a b c h x y) =
      P.computedProduct Q ((P.linearYonedaHomologyIsoExt R Y a).hom.hom x)
        ((Q.linearYonedaHomologyIsoExt R Z b).hom.hom y) h := by
  rw [computedProduct_eq_comp, linearHomologyProduct_toExt]

/-- The transported homology composition respects actual coefficient maps in its second factor. -/
theorem linearHomologyProduct_coefficient_naturality {Z' : C} (g : Z ⟶ Z')
    (h : a + b = c) (x : (P.linearYonedaComplex R Y).homology a)
    (y : (Q.linearYonedaComplex R Z).homology b) :
    (HomologicalComplex.homologyMap (P.linearYonedaCoefficientMap R g) c).hom
        (P.linearHomologyProduct R Q a b c h x y) =
      P.linearHomologyProduct R Q a b c h x
        ((HomologicalComplex.homologyMap (Q.linearYonedaCoefficientMap R g) b).hom y) := by
  apply (ModuleCat.mono_iff_injective (P.linearYonedaHomologyIsoExt R Z' c).hom).mp inferInstance
  have hP := ConcreteCategory.congr_hom (P.linearYonedaHomologyIsoExt_naturality R g c)
    (P.linearHomologyProduct R Q a b c h x y)
  have hQ := ConcreteCategory.congr_hom (Q.linearYonedaHomologyIsoExt_naturality R g b) y
  change (P.linearYonedaHomologyIsoExt R Z' c).hom.hom
      ((HomologicalComplex.homologyMap (P.linearYonedaCoefficientMap R g) c).hom
        (P.linearHomologyProduct R Q a b c h x y)) =
    ((P.linearYonedaHomologyIsoExt R Z c).hom.hom
      (P.linearHomologyProduct R Q a b c h x y)).comp (Ext.mk₀ g) (add_zero c) at hP
  change (Q.linearYonedaHomologyIsoExt R Z' b).hom.hom
      ((HomologicalComplex.homologyMap (Q.linearYonedaCoefficientMap R g) b).hom y) =
    ((Q.linearYonedaHomologyIsoExt R Z b).hom.hom y).comp (Ext.mk₀ g) (add_zero b) at hQ
  rw [linearHomologyProduct_toExt] at hP
  rw [linearHomologyProduct_toExt, hQ]
  exact hP.trans (Ext.comp_assoc _ _ _ h (add_zero b) (by omega))

end CategoryTheory.ProjectiveResolution
