/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.UnitalSBI
public import MathlibExt.Algebra.Homology.ShortComplex.NativeConeTriangleFunctor
public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Functorial native SBI models for left-unital algebras

The category records actual nonunital algebras with existence of a left unit.
Its morphisms are the existing multiplicative ground-linear maps. The current
public cyclic provider gives the actual SBI presentation and both original
short-complex legs. Native presentation identity/composition and tail naturality
make these models genuine functors, without selecting an output isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v

namespace ModuleCat.Algebra.Hochschild.NonUnital

/-- A nonunital algebra with an actual left-unit existence witness. -/
structure LeftUnitAlgebra (k : Type u) [CommRing k] where
  carrier : Type v
  [ring : NonUnitalRing carrier]
  [module : Module k carrier]
  [tower : IsScalarTower k carrier carrier]
  [comm : SMulCommClass k carrier carrier]
  hasLeftUnit : ∃ e : carrier, ∀ a : carrier, e * a = a

attribute [instance] LeftUnitAlgebra.ring LeftUnitAlgebra.module
  LeftUnitAlgebra.tower LeftUnitAlgebra.comm

instance (k : Type u) [CommRing k] : CoeSort (LeftUnitAlgebra.{u, v} k) (Type v) :=
  ⟨LeftUnitAlgebra.carrier⟩

variable (k : Type u) [CommRing k]

instance : Category (LeftUnitAlgebra.{u, v} k) where
  Hom A B := A →ₙₐ[k] B
  id A := NonUnitalAlgHom.id k A
  comp f g := g.comp f
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

/-- The current public left-unit regular Hochschild SBI presentation functor. -/
def leftUnitSBIPresentationFunctor :
    LeftUnitAlgebra.{u, v} k ⥤ ConnesSBIPresentation (A := ModuleCat.{max u v} k) where
  obj A := cyclicBConnesSBIPresentation k A A.hasLeftUnit
  map {A B} f := cyclicBConnesSBIPresentationMap f A.hasLeftUnit B.hasLeftUnit
  map_id A := cyclicBConnesSBIPresentationMap_id A.hasLeftUnit
  map_comp {A B C} f g :=
    cyclicBConnesSBIPresentationMap_comp f g A.hasLeftUnit B.hasLeftUnit C.hasLeftUnit

/-- The actual two-column SBI presentation functor on the same algebras. -/
def twoColumnSBIPresentationFunctor :
    LeftUnitAlgebra.{u, v} k ⥤ ConnesSBIPresentation (A := ModuleCat.{max u v} k) where
  obj A := cyclicConnesSBIPresentation k A
  map f := cyclicConnesSBIPresentationMap f
  map_id A := cyclicConnesSBIPresentationMap_id
  map_comp f g := cyclicConnesSBIPresentationMap_comp f g

/-- The native regular-Hochschild SBI diagram is functorial with its current public maps. -/
def leftUnitSBIDiagramFunctor :
    LeftUnitAlgebra.{u, v} k ⥤ NatSBIDiagram (A := ModuleCat.{max u v} k) :=
  leftUnitSBIPresentationFunctor k ⋙ ConnesSBIPresentation.sbiDiagramFunctor

/-- The native two-column SBI diagram on the same actual source objects. -/
def twoColumnSBIDiagramFunctor :
    LeftUnitAlgebra.{u, v} k ⥤ NatSBIDiagram (A := ModuleCat.{max u v} k) :=
  twoColumnSBIPresentationFunctor k ⋙ ConnesSBIPresentation.sbiDiagramFunctor

/-- The identity short-complex map and the actual first-column comparison
give the natural map of the two public SBI presentations. -/
def leftUnitToTwoColumnPresentation :
    leftUnitSBIPresentationFunctor k ⟶ twoColumnSBIPresentationFunctor k where
  app A :=
    { ordinaryMap := cyclicBToFirstTwo k A
      shortMap := 𝟙 (cyclicTwoColumnSequence k A)
      ordinaryComparison_naturality := by simp
      tailIso_naturality := by simp }
  naturality {A B} f := by
    apply ConnesSBIPresentation.hom_ext
    · exact cyclicBToFirstTwo_naturality f
    · simp

/-- The native SBI map retains the actual current public first-column homology map. -/
def leftUnitToTwoColumnDiagram :
    leftUnitSBIDiagramFunctor k ⟶ twoColumnSBIDiagramFunctor k :=
  whiskerRight (leftUnitToTwoColumnPresentation k) ConnesSBIPresentation.sbiDiagramFunctor

/-- The actual left-unit witness earns the ordinary homology comparison in every degree. -/
instance leftUnitToTwoColumnDiagram_hMap_isIso (A : LeftUnitAlgebra.{u, v} k) (n : ℕ) :
    IsIso (((leftUnitToTwoColumnDiagram k).app A).hMap n) := by
  change IsIso (HomologicalComplex.homologyMap (cyclicBToFirstTwo k A) n)
  letI := cyclicBToFirstTwo_quasiIso k A A.hasLeftUnit
  infer_instance

/-- Both models have the same actual cyclic complex, so the cyclic component is identity. -/
theorem leftUnitToTwoColumnDiagram_hcMap (A : LeftUnitAlgebra.{u, v} k) (n : ℕ) :
    ((leftUnitToTwoColumnDiagram k).app A).hcMap n = 𝟙 _ := by
  change HomologicalComplex.homologyMap (𝟙 (cyclicTotal k A)) n = _
  exact HomologicalComplex.homologyMap_id _ _

/-- The identity cyclic component is an isomorphism in every degree. -/
instance leftUnitToTwoColumnDiagram_hcMap_isIso
    (A : LeftUnitAlgebra.{u, v} k) (n : ℕ) :
    IsIso (((leftUnitToTwoColumnDiagram k).app A).hcMap n) := by
  rw [leftUnitToTwoColumnDiagram_hcMap]
  infer_instance

/-- The actual left-unit comparison and identity cyclic maps earn the
isomorphism of the whole native SBI diagram. -/
instance leftUnitToTwoColumnDiagram_app_isIso (A : LeftUnitAlgebra.{u, v} k) :
    IsIso ((leftUnitToTwoColumnDiagram k).app A) :=
  NatSBIDiagram.Hom.isIso_of_components ((leftUnitToTwoColumnDiagram k).app A)

/-- The regular and two-column SBI diagram functors are naturally isomorphic
through their constructed comparison maps. -/
def leftUnitTwoColumnDiagramComparison :
    leftUnitSBIDiagramFunctor k ≅ twoColumnSBIDiagramFunctor k :=
  NatIso.ofComponents (fun A => asIso ((leftUnitToTwoColumnDiagram k).app A))
    (fun f => (leftUnitToTwoColumnDiagram k).naturality f)

end ModuleCat.Algebra.Hochschild.NonUnital
