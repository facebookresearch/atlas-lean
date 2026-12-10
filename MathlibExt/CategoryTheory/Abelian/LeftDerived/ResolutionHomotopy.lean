/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Homotopy coherence of actual derived resolution models

An additive functor carries the native homotopy equivalence of two
projective resolutions to a homotopy equivalence of their image complexes.
Its homology isomorphism is exactly the comparison through the canonical
left-derived object. The functor need not preserve projective objects or
homology: in particular this applies to a nonflat tensor coefficient.

Any two augmentation-compatible maps over the same original morphism
give the same image homology map. These are statements about the actual
chosen chain maps, not supplied comparison or acyclicity assumptions.
-/

@[expose] public section
noncomputable section

universe u v u' v'

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughProjectives C]
  (F : C ⥤ D) [F.Additive]

/-- Two original compatible resolution maps over the same morphism have
the same image homology map under any additive functor. -/
theorem imageResolutionHomologyMap_eq
    {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ ψ : ProjectiveResolution.Hom P Q f) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom) n =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.hom) n :=
  (F.mapHomotopy (ProjectiveResolution.liftHomotopy f φ.hom ψ.hom
    φ.hom_comp_π ψ.hom_comp_π)).homologyMap_eq n

/-- The actual mapped native resolution homotopy equivalence gives the
same homology isomorphism as the two canonical derived comparisons. -/
theorem imageResolutionHomotopyIso_eq
    {X : C} (P Q : ProjectiveResolution X) (n : ℕ) :
    (F.mapHomotopyEquiv (ProjectiveResolution.homotopyEquiv P Q)).toHomologyIso n =
      (P.isoLeftDerivedObj F n).symm ≪≫ Q.isoLeftDerivedObj F n := by
  apply Iso.ext
  apply (cancel_epi (P.isoLeftDerivedObj F n).hom).1
  let φ := ProjectiveResolution.liftHom (𝟙 X) P Q
  have hφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ 𝟙 X := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 X) P Q φ.hom hφ F n
  simpa only [Functor.map_id, Category.id_comp, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc] using h.symm

end CategoryTheory.Functor
