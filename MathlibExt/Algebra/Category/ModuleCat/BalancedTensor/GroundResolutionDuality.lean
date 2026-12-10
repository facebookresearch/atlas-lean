/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundHomExactness
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComparison
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Arbitrary-left-module balanced Ext–Tor duality

Let `A` be a possibly noncommutative algebra over a commutative ground
ring `k`. For an arbitrary left module `X`, an arbitrary right module `N`
and a ground-injective target `I`, a genuine projective resolution of `X`
computes `Ext_A(X,Hom_k(N,I))` as `Hom_k(Tor^A(N,X),I)`.

The cochain comparison is the native positive linear Yoneda complex,
the actual balanced tensor–Hom coordinates and exact ground-linear dual
homology. The final tensor homology is the native left-derived functor
computed by the supplied projective resolution. Neither `X` nor `N` is
assumed flat, free or projective; the projective resolution is native data.
No algebra action on `I` or desired comparison is supplied.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ) (I : ModuleCat.{max uk uA v} k)

local instance groundResolutionTensor_additive :
    (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A N

/-- The existing balanced dual cochain comparison intertwines every
actual left complex map. This is positive precomposition on both sides. -/
@[reassoc] theorem groundBalancedDualComplexIso_naturality_left
    {P Q : ChainComplex (ModuleCat.{max uk uA v} A) ℕ} (f : P ⟶ Q) :
    HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA v} A)
        (rightCoefficientHom k A N I) (ComplexShape.down ℕ) f ≫
      (groundBalancedDualComplexIso k A N I P).hom =
    (groundBalancedDualComplexIso k A N I Q).hom ≫
      HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA v} k) I
        (ComplexShape.down ℕ)
        (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
          .mapHomologicalComplex (ComplexShape.down ℕ)).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  change groundBalancedDualEquiv k A N I (P.X n) (f.f n ≫ a) =
    (functor k A N).map (f.f n) ≫ groundBalancedDualEquiv k A N I (Q.X n) a
  exact groundBalancedDualEquiv_naturality_left k A N I (f.f n) a

variable {X : ModuleCat.{max uk uA v} A} (P : ProjectiveResolution X)

/-- Native positive Hom cochains of the supplied resolution are the
ground-linear dual of its actual balanced tensor complex. -/
def groundResolutionDualCochainIso :
    P.complex.linearYonedaObj k (rightCoefficientHom k A N I) ≅
      HomologicalComplex.linearDualComplex k (ModuleCat.{max uk uA v} k) I
        (ComplexShape.down ℕ)
        (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
          .mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) :=
  ChainComplex.linearYonedaObjIsoDual k (ModuleCat.{max uk uA v} A)
      (rightCoefficientHom k A N I) P.complex ≪≫
    groundBalancedDualComplexIso k A N I P.complex

/-- The comparison retains actual evaluation on the native balanced
representative of the chosen projective resolution term. -/
@[simp] theorem groundResolutionDualCochainIso_hom_f_mk
    (n : ℕ) (a : P.complex.X n ⟶ rightCoefficientHom k A N I)
    (m : N) (x : P.complex.X n) :
    (((groundResolutionDualCochainIso k A N I P).hom.f n).hom a).hom
      (TensorProduct.Balanced.mk k A N (P.complex.X n) m x) = a.hom x m :=
  groundBalancedDualEquiv_mk k A N I (P.complex.X n) a m x

/-- The native dual cochain square for any augmentation-compatible
resolution map, with the original tensor chain map on the right. -/
@[reassoc] theorem groundResolutionDualCochainIso_naturality
    {Y : ModuleCat.{max uk uA v} A} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    ChainComplex.linearYonedaMap k (ModuleCat.{max uk uA v} A)
        (rightCoefficientHom k A N I) φ.hom ≫
      (groundResolutionDualCochainIso k A N I P).hom =
    (groundResolutionDualCochainIso k A N I Q).hom ≫
      HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA v} k) I
        (ComplexShape.down ℕ)
        (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
          .mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom) := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, ChainComplex.linearYonedaObjIsoDual_naturality,
    Category.assoc, groundBalancedDualComplexIso_naturality_left]
  simp only [Category.assoc]

variable [Injective I]

/-- Cohomology of the actual resolution Hom complex is the ground Hom
module from native balanced Tor. The original resolution computes Tor;
ground injectivity alone supplies exact dual homology. -/
def groundResolutionCohomologyIsoTorHom (n : ℕ) :
    (P.complex.linearYonedaObj k (rightCoefficientHom k A N I)).homology n ≅
      ModuleCat.of k
        (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
          .leftDerived n).obj X →ₗ[k] I) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA v} k) (ComplexShape.up ℕ) n)
      .mapIso (groundResolutionDualCochainIso k A N I P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I
      (ComplexShape.down ℕ)
      (((functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
        .mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n ≪≫
    ((linearYoneda k (ModuleCat.{max uk uA v} k)).obj I).mapIso
      (P.isoLeftDerivedObj (functor k A N) n).op ≪≫
    (ModuleCat.homLinearEquiv (S := k) :
      (((functor k A N).leftDerived n).obj X ⟶ I) ≃ₗ[k]
        (((functor k A N).leftDerived n).obj X →ₗ[k] I)).toModuleIso

/-- First-variable native Ext from an arbitrary left module is the
ground-linear dual of native balanced Tor, computed by any supplied
genuine projective resolution. -/
def groundResolutionExtIsoTorHom (n : ℕ) :
    ((_root_.Ext k (ModuleCat.{max uk uA v} A) n).obj (op X)).obj
        (rightCoefficientHom k A N I) ≅
      ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) :=
  P.isoExt (R := k) n (rightCoefficientHom k A N I) ≪≫
    groundResolutionCohomologyIsoTorHom k A N I P n

/-- The comparison from Hom cohomology to native Ext, followed by the
Ext–Tor comparison, is the original tensor–Hom dual homology map. -/
@[reassoc] theorem groundResolutionExtIsoTorHom_comp_cohomology (n : ℕ) :
    (P.isoExt (R := k) n (rightCoefficientHom k A N I)).inv ≫
        (groundResolutionExtIsoTorHom k A N I P n).hom =
      (groundResolutionCohomologyIsoTorHom k A N I P n).hom := by
  simp only [groundResolutionExtIsoTorHom, Iso.trans_hom, Iso.inv_hom_id_assoc]

end ModuleCat.BalancedTensor
