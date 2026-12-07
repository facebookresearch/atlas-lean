/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.LeftUnitSBIModelFunctor
public import MathlibExt.Algebra.Homology.ConnesSBIPresentation.OrdinaryConeFunctor
public import MathlibExt.Algebra.Homology.ChainComplex.CoefficientShortComplexDiagramFunctor
public import MathlibExt.CategoryTheory.Triangulated.FunctorBoundaryWindow
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Left-unit ordinary and two-column coefficient SBI triangles

The actual left-unit contraction earns the comparison from the preferred
ordinary cone to the native two-column cone. Tensoring this homotopy
equivalence preserves it for arbitrary ground coefficients, including nonflat
ones. Native distinguished-triangle comparison gives the third component.
Naturality uses the current public presentation maps and requires no selected
left-unit preservation by a nonunital algebra map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.Algebra.Hochschild.NonUnital

variable (k : Type u) [CommRing k]
local notation "C" => ModuleCat.{max u v} k
local notation "E" => ModuleCat.{max u v w} k
local notation "Q" => HomotopyCategory.quotient E (.up ℤ)
local notation "Ext" => ComplexShape.embeddingDownNat.extendFunctor E
local notation "G" => ChainComplex.coefficientConeTriangleDiagramFunctor.{u, max u w, max u v} k
local notation "H" => HomotopyCategory.homologyFunctor E (.up ℤ) 0

/-- Native preferred-ordinary cone triangles as an algebra/coefficient functor. -/
def leftUnitOrdinaryCoefficientTriangleFunctor :
    LeftUnitAlgebra.{u, v} k ⥤
      (ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ))) :=
  leftUnitSBIPresentationFunctor k ⋙
    ConnesSBIPresentation.ordinaryShortComplexFunctor C ⋙ G

/-- The actual two-column inclusion triangles on the same input category. -/
def leftUnitTwoColumnCoefficientTriangleFunctor :
    LeftUnitAlgebra.{u, v} k ⥤
      (ModuleCat.{max u w} k ⥤ Triangle (HomotopyCategory E (.up ℤ))) :=
  leftUnitSBIPresentationFunctor k ⋙ ConnesSBIPresentation.shortComplexFunctor ⋙ G

/-- The original first-column comparison induces the actual native coefficient cone map. -/
def leftUnitCoefficientTriangleTransformation :
    leftUnitOrdinaryCoefficientTriangleFunctor.{u, v, w} k ⟶
      leftUnitTwoColumnCoefficientTriangleFunctor.{u, v, w} k :=
  whiskerRight
    (whiskerLeft (leftUnitSBIPresentationFunctor k)
      (ConnesSBIPresentation.ordinaryShortComplexComparison C)) G

/-- The actual first-column homotopy equivalence remains an isomorphism after
coefficient tensoring and native extension to the cochain homotopy category. -/
private theorem first_leg_isIso (A : LeftUnitAlgebra.{u, v} k)
    (M : ModuleCat.{max u w} k) :
    IsIso ((((leftUnitCoefficientTriangleTransformation.{u, v, w} k).app A).app M).hom₁) := by
  let e := A.hasLeftUnit.choose
  let h := cyclicBToFirstTwoHomotopyEquivOfLeftUnit k A e A.hasLeftUnit.choose_spec
  let T := (ModuleCat.tensorBifunctorAt.{u, max u w, max u v} k).obj M
  let q := HomotopyCategory.quotient E (.down ℕ)
  let emb := ComplexShape.embeddingDownNat
  change IsIso (Q.map (Ext.map ((T.mapHomologicalComplex (.down ℕ)).map
    (cyclicBToFirstTwo k A))))
  rw [← cyclicBToFirstTwoHomotopyEquivOfLeftUnit_hom k A e A.hasLeftUnit.choose_spec]
  letI : IsIso (q.map ((T.mapHomologicalComplex (.down ℕ)).map h.hom)) :=
    (HomotopyCategory.isoOfHomotopyEquiv (T.mapHomotopyEquiv h)).isIso_hom
  have hi : IsIso ((emb.extendHomotopyFunctor E).map
      (q.map ((T.mapHomologicalComplex (.down ℕ)).map h.hom))) := by infer_instance
  exact (NatIso.isIso_map_iff (emb.extendHomotopyFunctorFactors E) _).mp hi

/-- The actual mapped first-column homotopy and identity full map earn the
native cone comparison for every ground coefficient module. -/
instance leftUnitCoefficientTriangleTransformation_app_isIso
    (A : LeftUnitAlgebra.{u, v} k) (M : ModuleCat.{max u w} k) :
    IsIso (((leftUnitCoefficientTriangleTransformation.{u, v, w} k).app A).app M) := by
  let φ := ((leftUnitCoefficientTriangleTransformation.{u, v, w} k).app A).app M
  have h₁ : IsIso φ.hom₁ := first_leg_isIso k A M
  have h₂ : IsIso φ.hom₂ := by
    change IsIso (Q.map (Ext.map
      ((((ModuleCat.tensorBifunctorAt k).obj M).mapHomologicalComplex (.down ℕ)).map (𝟙 _))))
    rw [Functor.map_id, Functor.map_id, Functor.map_id]
    infer_instance
  have h₃ : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ
    (HomotopyCategory.mappingCone_triangleh_distinguished _)
    (HomotopyCategory.mappingCone_triangleh_distinguished _) h₁ h₂
  exact Triangle.isIso_of_isIsos φ h₁ h₂ h₃

/-- The earned native left-unit cone comparison, natural in both actual input variables. -/
def leftUnitCoefficientTriangleComparison :
    leftUnitOrdinaryCoefficientTriangleFunctor.{u, v, w} k ≅
      leftUnitTwoColumnCoefficientTriangleFunctor.{u, v, w} k :=
  NatIso.ofComponents
    (fun A => NatIso.ofComponents
      (fun M => asIso (((leftUnitCoefficientTriangleTransformation.{u, v, w} k).app A).app M))
      (fun f => ((leftUnitCoefficientTriangleTransformation.{u, v, w} k).app A).naturality f))
    (fun f => (leftUnitCoefficientTriangleTransformation.{u, v, w} k).naturality f)

/-- Native SBI boundary windows carry the earned ordinary-to-two-column
comparison on simultaneous nonunital algebra and coefficient maps. -/
def leftUnitCoefficientBoundaryWindowComparison
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    Functor.uncurry.obj (leftUnitOrdinaryCoefficientTriangleFunctor.{u, v, w} k) ⋙
        Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h ≅
      Functor.uncurry.obj (leftUnitTwoColumnCoefficientTriangleFunctor.{u, v, w} k) ⋙
        Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h :=
  isoWhiskerRight
    (Functor.uncurry.mapIso (leftUnitCoefficientTriangleComparison.{u, v, w} k))
    (Triangle.homologyBoundaryWindowFunctor H n₀ n₁ h)

end ModuleCat.Algebra.Homology.Hochschild.NonUnital
