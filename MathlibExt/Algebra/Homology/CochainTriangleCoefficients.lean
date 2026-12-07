/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.NativeCoefficientHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.Functor
public meta import Lean.Elab.Tactic.Omega

/-!
# Exact coefficient naturality of native cochain triangle boundaries

The native cohomology shift is computed by the actual shifted short complex.
An additive functor preserves its two signed degree charts and its middle
degree chart. Exactness then gives coefficient naturality of the native
homology shift and shifted cochain maps.

The connecting map of a cochain triangle is the native shifted homology map
of its third arrow. It is natural for triangle maps and exact coefficients.
Its identification with the native homotopy-category long exact sequence uses
the original homology-functor factors, not an assumed boundary equality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.CochainTriangleCoefficients

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The actual shifted short-complex comparison commutes with coefficients,
including both native shift signs. -/
theorem shiftShortComplex_coefficient_square (K : CochainComplex C ℤ)
    (s i j : ℤ) (h : s + i = j) :
    F.mapShortComplex.map ((shiftShortComplexFunctorIso C s i j h).hom.app K) =
      (shortComplexFunctor D (ComplexShape.up ℤ) i).map
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso s).hom.app K) ≫
        (shiftShortComplexFunctorIso D s i j h).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  ext <;> simp [shiftShortComplexFunctorIso, shiftShortComplexFunctor', shiftEval,
    HomologicalComplex.XIsoOfEq, Units.smul_def, Functor.map_zsmul, eqToHom_map,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The native exact coefficient homology comparison commutes with the
actual native homology shift, without a chosen model comparison hypothesis. -/
@[reassoc]
theorem shiftIso_coefficient (K : CochainComplex C ℤ) (s i j : ℤ) (h : s + i = j) :
    F.map (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso s i j h).hom.app K) ≫
        (NativeCoefficientHomology.iso F K j).hom =
      (NativeCoefficientHomology.iso F (K⟦s⟧) i).hom ≫
        homologyMap (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso s).hom.app K) i ≫
        ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftIso s i j h).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  simp only [ShiftSequence.shiftIso_hom_app]
  change F.map (ShortComplex.homologyMap ((shiftShortComplexFunctorIso C s i j h).hom.app K)) ≫
    ((K.sc j).mapHomologyIso F).inv = _
  rw [ShortComplex.mapHomologyIso_inv_naturality,
    shiftShortComplex_coefficient_square, ShortComplex.homologyMap_comp]
  simp only [ShiftSequence.shiftIso_hom_app, Category.assoc]; rfl

/-- Exact coefficient homology compares the actual native shifted homology
map of a cochain map with its actual mapped-and-shifted cochain map. -/
@[reassoc]
theorem shiftMap_coefficient {K L : CochainComplex C ℤ} {s : ℤ} (f : K ⟶ L⟦s⟧)
    (i j : ℤ) (h : s + i = j) :
    F.map ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f i j h) ≫
        (NativeCoefficientHomology.iso F L j).hom =
      (NativeCoefficientHomology.iso F K i).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) 0).shiftMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso s).hom.app L) i j h := by
  rw [Functor.shiftMap, F.map_comp, Category.assoc, shiftIso_coefficient,
    ← Category.assoc, NativeCoefficientHomology.iso_hom_naturality, Category.assoc,
    ← homologyMap_comp_assoc]
  rfl

end CochainComplex.CochainTriangleCoefficients

namespace CochainComplex.CochainTriangleHomology

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The native connecting map is the actual shifted homology map of the third
cochain-triangle arrow. -/
def boundary (T : Triangle (CochainComplex C ℤ)) (i j : ℤ) (h : i + 1 = j) :
    T.obj₃.homology i ⟶ T.obj₁.homology j :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
    T.mor₃ i j (by rw [add_comm 1, h])

/-- The original homotopy-category sequence has exactly this connecting map
under its original native homology-functor identifications. -/
@[reassoc]
theorem homotopy_boundary (T : Triangle (CochainComplex C ℤ)) (i j : ℤ) (h : i + 1 = j) :
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj T) i j h =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).hom.app T.obj₃ ≫
        boundary T i j h ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) j).inv.app T.obj₁ :=
  homologySequenceδ_quotient_mapTriangle_obj T i j h

/-- Native connecting maps are natural under the actual third-arrow square. -/
@[reassoc]
theorem boundary_naturality {T U : Triangle (CochainComplex C ℤ)} (a : T ⟶ U)
    (i j : ℤ) (h : i + 1 = j) :
    homologyMap a.hom₃ i ≫ boundary U i j h =
      boundary T i j h ≫ homologyMap a.hom₁ j := by
  rw [boundary, boundary, ← Functor.shiftMap_comp', ← a.comm₃, Functor.shiftMap_comp]

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Exact coefficients commute with the actual native third-arrow boundary. -/
@[reassoc]
theorem boundary_coefficient (T : Triangle (CochainComplex C ℤ))
    (i j : ℤ) (h : i + 1 = j) :
    F.map (boundary T i j h) ≫ (NativeCoefficientHomology.iso F T.obj₁ j).hom =
      (NativeCoefficientHomology.iso F T.obj₃ i).hom ≫
        boundary ((F.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.obj T) i j h :=
  CochainTriangleCoefficients.shiftMap_coefficient F T.mor₃ i j (by rw [add_comm 1, h])

/-- A native coefficient triangle map gives the full connecting-map square
on actual native cohomology, including the mapped source boundary. -/
@[reassoc]
theorem boundary_coefficient_triangle_map (T : Triangle (CochainComplex C ℤ))
    (U : Triangle (CochainComplex D ℤ))
    (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).mapTriangle.obj T ⟶ U)
    (i j : ℤ) (h : i + 1 = j) :
    F.map (boundary T i j h) ≫ (NativeCoefficientHomology.iso F T.obj₁ j).hom ≫
        homologyMap a.hom₁ j =
      (NativeCoefficientHomology.iso F T.obj₃ i).hom ≫ homologyMap a.hom₃ i ≫
        boundary U i j h := by
  rw [boundary_coefficient_assoc, boundary_naturality]

end Coefficients

end CochainComplex.CochainTriangleHomology
