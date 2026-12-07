/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Etale.Field
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FinitelyPresentedEtaleShape

/-!
# Coreduced finite-dimensional real affine representables

A finite-dimensional reduced real algebra is étale: its Artinian product decomposition
has finite separable residue fields. Its affine representable therefore has an invertible
shape unit. Conversely, for a finite-dimensional algebra, injectivity of that unit at
its own affine stage implies reducedness. The quotient has a section because the reduced
algebra is again finite-dimensional and its own representable has an invertible shape unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

/-- A finite reduced algebra over a characteristic-zero field is étale. Its residue fields
are finite and separable, with no need to identify their individual field isomorphism types. -/
theorem etale_of_finite_reduced_charZero (K S : Type*) [Field K] [CharZero K] [CommRing S]
    [Algebra K S] [Module.Finite K S] [IsReduced S] : Algebra.Etale K S := by
  let : IsArtinianRing S := IsArtinianRing.of_finite K S
  let (p : MaximalSpectrum S) : Field (S ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  refine (Algebra.Etale.iff_exists_algEquiv_prod K S).2
    ⟨MaximalSpectrum S, inferInstance, (fun p ↦ S ⧸ p.asIdeal), (fun _ ↦ inferInstance),
      (fun _ ↦ Ideal.Quotient.algebra K), (IsArtinianRing.equivPi S).restrictScalars K, ?_⟩
  intro p
  have : Module.Finite K (S ⧸ p.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K p.asIdeal)
  exact ⟨inferInstance, inferInstance⟩

universe w

/-- The actual affine representable of a finite-dimensional reduced real algebra is
isomorphic to its infinitesimal shape via the shape unit. -/
def finiteDimensionalReducedShapeUnitIso (A : CommAlgCat.{0} ℝ)
    [FiniteDimensional ℝ A] [IsReduced A] :
    uliftYoneda.{w}.obj (op A) ≅ infinitesimalShape.obj (uliftYoneda.{w}.obj (op A)) := by
  letI := etale_of_finite_reduced_charZero ℝ A
  exact finitelyPresentedEtaleShapeUnitIso A

/-- The forward morphism is the actual shape unit of the affine representable. -/
@[simp]
theorem finiteDimensionalReducedShapeUnitIso_hom (A : CommAlgCat.{0} ℝ)
    [FiniteDimensional ℝ A] [IsReduced A] :
    (finiteDimensionalReducedShapeUnitIso.{w} A).hom = shapeUnit.app (uliftYoneda.{w}.obj (op A)) :=
  rfl

/-- In finite dimension, injectivity at the representable's own stage already forces the
algebra to be reduced: the quotient splits, and the identity and the resulting projection
have the same image under the shape unit. -/
theorem isReduced_of_injective_shapeUnit_ownStage (A : CommAlgCat.{0} ℝ)
    [FiniteDimensional ℝ A]
    (h : Function.Injective ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op A)))) :
    IsReduced A := by
  let B := (reductionFunctor ℝ).obj A
  let q : A ⟶ B := (reductionUnit ℝ).app A
  have : FiniteDimensional ℝ B :=
    Module.Finite.of_surjective q.hom.toLinearMap Ideal.Quotient.mk_surjective
  have : IsReduced B := isReduced_reduction A
  let Y := uliftYoneda.{w}.obj (op B)
  let u := finiteDimensionalReducedShapeUnitIso.{w} B
  let x : (infinitesimalShape.obj Y).obj (op (op A)) := ULift.up (𝟙 B).op
  let s : B ⟶ A := (u.inv.app (op (op A)) x).down.unop
  have hs : s ≫ q = 𝟙 B := by
    have hs' := congrArg (fun f : infinitesimalShape.obj Y ⟶ infinitesimalShape.obj Y ↦
      (f.app (op (op A)) x).down.unop) u.inv_hom_id
    exact hs'
  let Z := uliftYoneda.{w}.obj (op A)
  have hcollapse : (shapeUnit.app Z).app (op (op A)) (ULift.up (𝟙 A).op) =
      (shapeUnit.app Z).app (op (op A)) (ULift.up (q ≫ s).op) := by
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    change (𝟙 A) ≫ q = (q ≫ s) ≫ q
    rw [Category.assoc, hs, Category.id_comp, Category.comp_id]
  have heq : (𝟙 A : A ⟶ A) = q ≫ s :=
    congrArg (fun y : Z.obj (op (op A)) ↦ y.down.unop) (h hcollapse)
  refine isReduced_of_injective q.hom ?_
  intro a b hab
  have hr (z : A) : z = s (q z) := congrArg (fun m : A ⟶ A ↦ m z) heq
  exact (hr a).trans ((congrArg s hab).trans (hr b).symm)

/-- A finite-dimensional real algebra has an ambient coreduced representable exactly
when the original algebra is reduced. -/
theorem isIso_shapeUnit_yoneda_iff_isReduced_of_finiteDimensional (A : CommAlgCat.{0} ℝ)
    [FiniteDimensional ℝ A] :
    IsIso (shapeUnit.app (uliftYoneda.{w}.obj (op A))) ↔ IsReduced A := by
  constructor
  · intro h
    let := h
    exact isReduced_of_injective_shapeUnit_ownStage.{w} A
      ((isIso_iff_bijective _).mp (inferInstance :
        IsIso ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op A))))).1
  · intro h
    let := h
    exact (finiteDimensionalReducedShapeUnitIso.{w} A).isIso_hom

end SyntheticDifferentialGeometry.Affine
