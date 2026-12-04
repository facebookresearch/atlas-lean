/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.CategoryTheory.Abelian.DerivedKilledBy
public import MathlibExt.CategoryTheory.Preadditive.TorsionNormalization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ComputedAcyclicNormalization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SignedBoundaryCompatibility

/-!
# Acyclic comparisons on objects killed by two

In a preadditive category, triangular sign normalization is the identity
on maps whose source or target is killed by two. For right-derived
functors between abelian categories with injective resolutions, the
acyclic-resolution comparisons and connecting maps therefore have
unsigned compatibility on two-torsion resolved objects.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v u' v'
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive. If `2 • 𝟙 X=0`, the normalization
automorphism on `R^nF(X)` is the identity for every `n`. -/
theorem rightDerived_normalizationIso_app_eq_refl {X : C} (hX : IsKilledBy X 2) (n : ℕ) :
    ((F.rightDerived n).acyclicResolutionNormalizationIso n).app X =
      Iso.refl ((F.rightDerived n).obj X) :=
  (F.rightDerived_obj_isKilledBy hX n).normalization_iso_eq_refl n

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain
complexes with `R^(j+1)F(I^q)=0` for every `q,j`. If `2 • 𝟙 X=0`, the signed-corrected
acyclic comparison `R^nF(X) ≅ Hⁿ(F(I))` equals the acyclic
comparison before scalar correction. -/
theorem rightDerivedNormalizedAcyclicComparison_eq_retained [PreservesFiniteLimits F]
    {X : C} (hX : IsKilledBy X 2)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) (n : ℕ) :
    F.rightDerivedNormalizedAcyclicComparison I ι hI n =
      F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n := by
  apply Iso.ext
  change (ProjectiveResolution.acyclicResolutionNormalizationSign n •
      𝟙 ((F.rightDerived n).obj X)) ≫
      (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n).hom = _
  rw [zsmul_comp, Category.id_comp]
  exact (F.rightDerived_obj_isKilledBy hX n).normalization_sign_hom_source _ n

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain
complexes with `R^(j+1)F(I^q)=0` for every `q,j`. If `2 • 𝟙 X=0`, an augmented map
`a : I → J` into an injective resolution of `Y`, over
`f : X → Y`, gives the unsigned comparison square
`comparison_I ≫ Hⁿ(F(a)) = R^nF(f) ≫ comparison_J`. -/
theorem rightDerivedAcyclicComparison_toInjective_of_twoTorsion [PreservesFiniteLimits F]
    {X Y : C} (hX : IsKilledBy X 2)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q)))
    (J : InjectiveResolution Y) (f : X ⟶ Y) (a : I ⟶ J.cocomplex)
    (h : ι ≫ a = (CochainComplex.single₀ C).map f ≫ J.ι) (n : ℕ) :
    (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map a) n =
    (F.rightDerived n).map f ≫ (J.isoRightDerivedObj F n).hom := by
  have hs := F.rightDerivedAcyclicComparison_toInjective_signed I ι hI J f a h n
  exact hs.trans ((F.rightDerived_obj_isKilledBy hX n).normalization_sign_hom_source _ n)

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. For an
injective resolution `J` of `X` with acyclic terms and
`2 • 𝟙 X=0`, the acyclic comparison on `J` equals
`J.isoRightDerivedObj F n` in every degree. -/
theorem rightDerivedAcyclicComparison_injective_of_twoTorsion [PreservesFiniteLimits F]
    {X : C} (hX : IsKilledBy X 2) (J : InjectiveResolution X)
    (hJ : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (J.cocomplex.X q))) (n : ℕ) :
    F.rightDerivedObjIsoHomologyOfAcyclicResolution J.cocomplex J.ι hJ n =
      J.isoRightDerivedObj F n := by
  rw [← F.rightDerivedNormalizedAcyclicComparison_eq_retained hX]
  exact F.rightDerivedNormalizedAcyclicComparison_injective J hJ n

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain
complexes with `R^(j+1)F(I^q)=0` for every `q,j`. If `2 • 𝟙 X=0`, the computed map
`Hⁿ(F(I)) → R^nF(X)` is the inverse of the acyclic comparison. -/
theorem augmentedResolutionToRightDerivedHom_eq_retained_inv_of_twoTorsion
    [PreservesFiniteLimits F] {X : C} (hX : IsKilledBy X 2)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) (n : ℕ) :
    F.augmentedResolutionToRightDerivedHom I ι n =
      (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n).inv := by
  rw [F.augmentedResolutionToRightDerivedHom_eq_signed_retained_inv I ι hI n]
  exact (F.rightDerived_obj_isKilledBy hX n).normalization_sign_hom_target _ n

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain
complexes with `R^(j+1)F(I^q)=0` for every `q,j`. If `2 • 𝟙 X=0`, the forward
acyclic comparison followed by the computed inverse map is
`𝟙 (R^nF(X))`. -/
theorem augmentedResolutionToRightDerivedHom_retained_composition_of_twoTorsion
    [PreservesFiniteLimits F] {X : C} (hX : IsKilledBy X 2)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) (n : ℕ) :
    (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n).hom ≫
      F.augmentedResolutionToRightDerivedHom I ι n =
      𝟙 ((F.rightDerived n).obj X) := by
  rw [F.augmentedResolutionToRightDerivedHom_eq_retained_inv_of_twoTorsion hX I ι hI n]
  exact Iso.hom_inv_id _

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive and preserve finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain
complexes with `R^(j+1)F(I^q)=0` for every `q,j`. If `m • 𝟙 X=0`, the object
`Hⁿ(F(I))` is also killed by `m` in every degree `n`. -/
theorem rightDerivedAcyclicHomology_isKilledBy [PreservesFiniteLimits F]
    {X : C} {m : ℕ} (hX : IsKilledBy X m)
    (I : CochainComplex C ℕ) (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) (n : ℕ) :
    IsKilledBy (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).homology n) m :=
  (F.rightDerived_obj_isKilledBy hX n).of_iso
    (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI n)

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive. For a short exact sequence `S` with
third object killed by two, the adjacent sign
`(-1)^(n+1)` fixes the boundary `R^nF(S.X₃) → R^(n+1)F(S.X₁)`. -/
theorem rightDerivedConnecting_sign_of_twoTorsion
    (S : ShortComplex.ShortExactSequences C) (hS : IsKilledBy S.obj.X₃ 2) (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1)) • (F.rightDerivedConnecting n).app S =
      (F.rightDerivedConnecting n).app S :=
  (F.rightDerived_obj_isKilledBy hS n).neg_one_pow_zsmul_hom_source _ (n + 1)

/-- Let `C`, `D` be abelian, with injective resolutions in `C`, and
let `F : C → D` be additive. For a short exact sequence `S` with
third object killed by two, conjugating its right-derived
connecting map by the degree-`n` source and degree-`n+1`
target normalization automorphisms leaves that connecting map unchanged. -/
theorem rightDerivedConnecting_normalization_conjugate_of_twoTorsion
    (S : ShortComplex.ShortExactSequences C) (hS : IsKilledBy S.obj.X₃ 2) (n : ℕ) :
    ((F.rightDerived n).acyclicResolutionNormalizationIso n).hom.app S.obj.X₃ ≫
      (F.rightDerivedConnecting n).app S ≫
      ((F.rightDerived (n + 1)).acyclicResolutionNormalizationIso (n + 1)).inv.app S.obj.X₁ =
      (F.rightDerivedConnecting n).app S := by
  rw [F.rightDerivedConnecting_normalization_conjugate_closed]
  exact F.rightDerivedConnecting_sign_of_twoTorsion S hS n

end CategoryTheory.Functor
