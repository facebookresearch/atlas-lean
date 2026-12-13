/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Cocycles under an additive functor

Mapping the component morphisms of a cocycle under an additive functor
gives a cocycle in the image complexes. This construction agrees with
mapping the corresponding shifted morphism and with precomposition,
postcomposition and the native single-complex comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]

section General

variable [Preadditive C] [Preadditive D]
  {K L K' L' : CochainComplex C ℤ} {n : ℤ}

/-- The cocycle obtained by mapping its literal component morphisms. -/
def map (z : Cocycle K L n) (F : C ⥤ D) [F.Additive] :
    Cocycle ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n :=
  Cocycle.mk ((z : Cochain K L n).map F) (n + 1) rfl
    (by rw [δ_map, z.δ_eq_zero, Cochain.map_zero])

/-- The underlying mapped cochain is the native componentwise map. -/
@[simp]
theorem coe_map (z : Cocycle K L n) (F : C ⥤ D) [F.Additive] :
    ((z.map F) : Cochain _ _ n) = (z : Cochain K L n).map F := rfl

@[simp]
theorem map_zero (F : C ⥤ D) [F.Additive] : (0 : Cocycle K L n).map F = 0 := by
  apply Cocycle.ext
  simp only [coe_map, coe_zero, Cochain.map_zero]

@[simp]
theorem map_add (z z' : Cocycle K L n) (F : C ⥤ D) [F.Additive] :
    (z + z').map F = z.map F + z'.map F := by
  apply Cocycle.ext
  simp only [coe_map, coe_add, Cochain.map_add]

/-- Mapping the cocycle agrees with mapping its native shifted morphism. -/
theorem equivHomShift_symm_map (z : Cocycle K L n) (F : C ⥤ D) [F.Additive] :
    equivHomShift.symm (z.map F) =
      ShiftedHom.map (equivHomShift.symm z) (F.mapHomologicalComplex (ComplexShape.up ℤ)) := by
  ext p
  simp [equivHomShift_symm_apply, map, ShiftedHom.map, Cochain.rightShift,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, Functor.map_comp]

/-- Componentwise mapping commutes with precomposition by an actual
map of complexes. -/
@[simp]
theorem map_precomp (z : Cocycle K L n) (f : K' ⟶ K) (F : C ⥤ D) [F.Additive] :
    (z.precomp f).map F =
      (z.map F).precomp ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  apply Cocycle.ext
  simp [map, Cocycle.precomp, Cocycle.mk, Cochain.map_comp, Cochain.map_ofHom]

/-- Componentwise mapping commutes with postcomposition by an actual
map of complexes. -/
@[simp]
theorem map_postcomp (z : Cocycle K L n) (f : L ⟶ L') (F : C ⥤ D) [F.Additive] :
    (z.postcomp f).map F =
      (z.map F).postcomp ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  apply Cocycle.ext
  simp [map, Cocycle.postcomp, Cocycle.mk, Cochain.map_comp, Cochain.map_ofHom]

end General

section Single

variable [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X : C} {K : CochainComplex C ℤ} {p q n : ℤ}

/-- A literal cocycle from a single complex maps to the literal image
morphism after the native single-complex comparison. -/
theorem fromSingleMk_map (f : X ⟶ K.X q) (h : p + n = q)
    (q' : ℤ) (hq' : q + 1 = q') (hf : f ≫ K.d q q' = 0) :
    ((fromSingleMk f h q' hq' hf).map F).precomp
        ((F.mapCochainComplexSingleFunctor p).inv.app X) =
      fromSingleMk (F.map f) h q' hq' (by
        change F.map f ≫ F.map (K.d q q') = 0
        rw [← F.map_comp, hf, F.map_zero]) := by
  apply Cocycle.ext
  apply (Cochain.fromSingleEquiv h).injective
  simp [map, Cocycle.precomp, Cocycle.mk, Cochain.fromSingleEquiv,
    Cochain.comp_v, Cochain.ofHom_v,
    CategoryTheory.Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    CategoryTheory.Category.assoc (obj := D), ← Functor.map_comp]

end Single

end CochainComplex.HomComplex.Cocycle
