/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryNaturality

/-!
# Bifunctorial Tor computation of the earned module factory

In cohomological degree -n the factory computes the existing n-th tensor-derived
bifunctor. The comparison preserves both actual module maps and coefficient maps. Object
naturality is obtained by the actual projective lift and the native homology extension
comparison, rather than by supplying a naturality certificate. Positive factory homology
vanishes on projective modules as a consequence of native derived-functor vanishing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Take cohomological degree -n homology of the whole module factory bifunctor. -/
def moduleFactoryHomologyBifunctor (n : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤
    ModuleCat.{u} R where
  obj M := moduleFactoryHomology R M n
  map f := whiskerRight ((moduleDerivedTensorFactory R).map f)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ)))
  map_id M := by simp
  map_comp f g := by simp [Functor.map_comp]

/-- The factory's n-th Tor computation respects every original object-module map.
Any compatible actual projective lift computes the same map. -/
theorem moduleFactoryTorNatIso_object_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) (n : ℕ) (N : ModuleCat.{u} R) :
    ((moduleFactoryHomologyBifunctor (R := R) n).map f).app N ≫
        (moduleFactoryTorNatIso R Q' n).hom.app N =
      (moduleFactoryTorNatIso R Q n).hom.app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N := by
  let HD := DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))
  let ψ := (coefficientComplexMap φ).app N
  let T := projectiveTorNatIso R Q n
  let T' := projectiveTorNatIso R Q' n
  have hC := congrArg HD.map
    (moduleTensorProjectiveComputationIso_object_naturality f Q Q' φ comm N)
  simp only [Functor.map_comp] at hC
  have hE := (extendedDerivedHomologyIso R n).hom.naturality ψ
  have hT := projectiveTorNatIso_object_naturality f Q Q' φ comm n N
  have hTinv : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
      (ComplexShape.down ℕ) n).map ψ ≫ T'.inv.app N =
    T.inv.app N ≫ (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N := by
    apply (cancel_epi (T.hom.app N)).1
    rw [← Category.assoc, ← hT]
    simp only [Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc,
      Category.comp_id]
  change HD.map (((moduleDerivedTensorFactory R).map f).app N) ≫
      (HD.map ((moduleTensorProjectiveComputationIso R Q').hom.app N) ≫
        (extendedDerivedHomologyIso R n).hom.app _ ≫ T'.inv.app N) =
    (HD.map ((moduleTensorProjectiveComputationIso R Q).hom.app N) ≫
      (extendedDerivedHomologyIso R n).hom.app _ ≫ T.inv.app N) ≫ _
  rw [← Category.assoc, hC, Category.assoc,
    ← Category.assoc (HD.map (DerivedCategory.Q.map
      (HomologicalComplex.extendMap ψ ComplexShape.embeddingDownNat))),
    hE, Category.assoc, hTinv]
  simp only [Category.assoc]

/-- The actual factory homology and the existing tensor-derived bifunctor are naturally
isomorphic in both modules, using actual native chosen projective resolutions. -/
def moduleFactoryTorComparison (n : ℕ) :
    moduleFactoryHomologyBifunctor (R := R) n ≅
      (curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n :=
  NatIso.ofComponents
    (fun M => moduleFactoryTorNatIso R (projectiveResolution M) n)
    (fun {M M'} f => by
      ext N
      exact moduleFactoryTorNatIso_object_naturality f _ _ _
        (ProjectiveResolution.lift_commutes_zero f _ _) n N)

/-- The full Tor comparison preserves simultaneous object and coefficient maps. -/
theorem moduleFactoryTorComparison_mixed_naturality
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') (n : ℕ) :
    (((moduleFactoryHomologyBifunctor (R := R) n).map f).app N ≫
        ((moduleFactoryHomologyBifunctor (R := R) n).obj M').map g) ≫
      ((moduleFactoryTorComparison (R := R) n).hom.app M').app N' =
    ((moduleFactoryTorComparison (R := R) n).hom.app M).app N ≫
      ((((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).map f).app N ≫
        (((curriedTensor (ModuleCat.{u} R)).leftDerivedBifunctor n).obj M').map g) := by
  rw [Category.assoc, ((moduleFactoryTorComparison (R := R) n).hom.app M').naturality g,
    ← Category.assoc]
  have h := congrArg (fun α => α.app N)
    ((moduleFactoryTorComparison (R := R) n).hom.naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

/-- The factory's positive homology vanishes on projective input modules, for arbitrary
coefficient modules. This is earned from native projective derived-functor vanishing. -/
theorem moduleFactoryHomology_projective_isZero
    (M : ModuleCat.{u} R) [Projective M] (N : ModuleCat.{u} R) (n : ℕ) :
    IsZero ((moduleFactoryHomology R M (n + 1)).obj N) := by
  let H := (curriedTensor (ModuleCat.{u} R)).flip.obj N
  have hz : IsZero ((H.leftDerived (n + 1)).obj M) :=
    H.isZero_leftDerived_obj_projective_succ n M
  exact IsZero.of_iso hz ((moduleFactoryTorNatIso R (projectiveResolution M) (n + 1)).app N)

end ModuleCat.DerivedTensor
