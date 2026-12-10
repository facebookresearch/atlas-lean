/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.QuasiIsoProjectiveComparison
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Native cylinders as actual projective comparison models

The native cylinder of a nonnegative projective resolution is again a
projective resolution. Its actual projection and both actual inclusions
are comparison maps at identity endpoints. Component projectivity and
the augmentation quasi-isomorphism are proved from the cylinder data.
The two inclusions are distinct when degree zero is nonzero, so the
projection supplies a genuine nonisomorphic quasi-isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe w v u

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C} (P : ProjectiveResolution X)

private theorem cylinder_projective (n : ℕ) : Projective (P.complex.cylinder.X n) := by
  letI : Projective ((P.complex ⊞ P.complex).X n) :=
    Projective.of_iso (HomologicalComplex.biprodXIso P.complex P.complex n).symm inferInstance
  let f : P.complex ⟶ P.complex ⊞ P.complex := biprod.lift (𝟙 P.complex) (-𝟙 P.complex)
  change Projective (homotopyCofiber.X f n)
  by_cases h : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
  · exact Projective.of_iso (homotopyCofiber.XIsoBiprod f n _ h).symm inferInstance
  · exact Projective.of_iso (homotopyCofiber.XIso f n h).symm inferInstance

private theorem cylinder_projection_quasiIso : QuasiIso (cylinder.π P.complex) := by
  let e := cylinder.homotopyEquiv P.complex
    (fun j : ℕ => ⟨j + 1, rfl⟩)
  change QuasiIso e.hom
  infer_instance

/-- The actual native cylinder complex with its projected augmentation is a resolution. -/
def cylinderResolution : ProjectiveResolution X where
  complex := P.complex.cylinder
  projective := cylinder_projective P
  π := cylinder.π P.complex ≫ P.π
  quasiIso := by
    letI := cylinder_projection_quasiIso P
    infer_instance

/-- The actual projection is a comparison map at the identity endpoint. -/
def cylinderProjection : Hom P.cylinderResolution P (𝟙 X) where
  hom := cylinder.π P.complex
  hom_f_zero_comp_π_f_zero := by
    change (cylinder.π P.complex).f 0 ≫ P.π.f 0 =
      (cylinder.π P.complex ≫ P.π).f 0 ≫ ((ChainComplex.single₀ C).map (𝟙 X)).f 0
    simp only [Functor.map_id, HomologicalComplex.id_f, HomologicalComplex.comp_f,
      Category.comp_id]

/-- The native cylinder comparison projection is an actual chain quasi-isomorphism. -/
instance cylinderProjection_hom_quasiIso : QuasiIso P.cylinderProjection.hom :=
  cylinder_projection_quasiIso P

/-- The actual first cylinder inclusion is an identity-endpoint comparison. -/
def cylinderInclusion₀ : Hom P P.cylinderResolution (𝟙 X) where
  hom := cylinder.ι₀ P.complex
  hom_f_zero_comp_π_f_zero := by
    have h : cylinder.ι₀ P.complex ≫ (cylinder.π P.complex ≫ P.π) =
        P.π ≫ (ChainComplex.single₀ C).map (𝟙 X) := by
      simp only [Functor.map_id, Category.comp_id, ← Category.assoc,
        cylinder.ι₀_π, Category.id_comp]
    simpa only [HomologicalComplex.comp_f] using congrArg (fun f => f.f 0) h

/-- The actual second cylinder inclusion is an identity-endpoint comparison. -/
def cylinderInclusion₁ : Hom P P.cylinderResolution (𝟙 X) where
  hom := cylinder.ι₁ P.complex
  hom_f_zero_comp_π_f_zero := by
    have h : cylinder.ι₁ P.complex ≫ (cylinder.π P.complex ≫ P.π) =
        P.π ≫ (ChainComplex.single₀ C).map (𝟙 X) := by
      simp only [Functor.map_id, Category.comp_id, ← Category.assoc,
        cylinder.ι₁_π, Category.id_comp]
    simpa only [HomologicalComplex.comp_f] using congrArg (fun f => f.f 0) h

/-- Both literal inclusions have the same actual projected composite. -/
theorem cylinder_inclusion_projection :
    P.cylinderInclusion₀.hom ≫ P.cylinderProjection.hom = 𝟙 P.complex ∧
      P.cylinderInclusion₁.hom ≫ P.cylinderProjection.hom = 𝟙 P.complex :=
  ⟨cylinder.ι₀_π P.complex, cylinder.ι₁_π P.complex⟩

/-- A nonzero degree-zero term distinguishes the actual two cylinder maps. -/
theorem cylinder_inclusions_ne (hP : (𝟙 (P.complex.X 0)) ≠ 0) :
    P.cylinderInclusion₀.hom ≠ P.cylinderInclusion₁.hom := by
  intro h
  let f : P.complex ⟶ P.complex ⊞ P.complex := biprod.lift (𝟙 P.complex) (-𝟙 P.complex)
  have hv := congrArg (fun a : P.complex ⟶ P.complex.cylinder =>
    a.f 0 ≫ homotopyCofiber.sndX f 0 ≫ (biprod.fst : P.complex ⊞ P.complex ⟶ P.complex).f 0) h
  change (biprod.inl : P.complex ⟶ P.complex ⊞ P.complex).f 0 ≫
      homotopyCofiber.inrX f 0 ≫ homotopyCofiber.sndX f 0 ≫
        (biprod.fst : P.complex ⊞ P.complex ⟶ P.complex).f 0 =
    (biprod.inr : P.complex ⟶ P.complex ⊞ P.complex).f 0 ≫
      homotopyCofiber.inrX f 0 ≫ homotopyCofiber.sndX f 0 ≫
        (biprod.fst : P.complex ⊞ P.complex ⟶ P.complex).f 0 at hv
  simp only [Category.assoc, homotopyCofiber.inrX_sndX_assoc, Category.id_comp,
    HomologicalComplex.biprod_inl_fst_f, HomologicalComplex.biprod_inr_fst_f] at hv
  exact hP hv

/-- The projection is genuinely nonmonic when the degree-zero source term is nonzero. -/
theorem cylinder_projection_not_mono (hP : (𝟙 (P.complex.X 0)) ≠ 0) :
    ¬ Mono P.cylinderProjection.hom := by
  intro h
  letI := h
  apply P.cylinder_inclusions_ne hP
  apply (cancel_mono P.cylinderProjection.hom).mp
  exact (P.cylinder_inclusion_projection).1.trans (P.cylinder_inclusion_projection).2.symm

variable [HasExt.{w} C]

/-- Every actual cylinder comparison computes the published canonical graded ring change. -/
theorem cylinder_gradedEnd_transport (x : CochainComplex.HomComplex.CohomologyClass.PositiveEnd
    P.cochainComplex) :
    CochainComplex.HomComplex.CohomologyClass.gradedEndEquivOfQuasiIso
        Int.ofNatHom.toAddMonoidHom P.cylinderInclusion₀.hom' x =
      P.gradedEndModelChange P.cylinderResolution x :=
  (gradedEndModelChange_eq_quasiIso_transport P.cylinderInclusion₀ x).symm

/-- Distinct actual cylinder inclusions give equal coefficient transports for every module. -/
theorem cylinder_source_transport_independent {Y : C} {n : ℕ}
    (x : CochainComplex.HomComplex.CohomologyClass P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) :
    CochainComplex.HomComplex.CohomologyClass.sourceEquivOfQuasiIso
        P.cylinderInclusion₀.hom' (n : ℤ) x =
      CochainComplex.HomComplex.CohomologyClass.sourceEquivOfQuasiIso
        P.cylinderInclusion₁.hom' (n : ℤ) x :=
  sourceQuasiIsoTransport_comparison_independent P.cylinderInclusion₀ P.cylinderInclusion₁ x

end CategoryTheory.ProjectiveResolution
