/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Toskua
Released under the Apache License, Version 2.0.
-/
module

import MathlibExt.Algebra.Homology.KInjective.Enlargement
import MathlibExt.Algebra.Homology.KInjective.SmallAcyclicComplexes
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
meta import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KInjectiveTests

def preliminaryEnlargement : FunctorialInjectiveEnlargement (ModuleCat.{0} ℤ) :=
  (exists_functorialInjectiveEnlargement (ModuleCat.{0} ℤ)).some

example : QuasiIso (preliminaryEnlargement.inclusion.app originalComplex) :=
  preliminaryEnlargement.quasiIso originalComplex

example (n : ℤ) :
    ∃ (I : ModuleCat.{0} ℤ), Injective I ∧
      ∃ (toI : originalComplex.X n ⟶ I)
        (into : I ⟶ (preliminaryEnlargement.functor.obj originalComplex).X n),
        Mono into ∧ toI ≫ into = (preliminaryEnlargement.inclusion.app originalComplex).f n :=
  preliminaryEnlargement.factors_through_injective_subobject originalComplex n

example :
    (preliminaryEnlargement.functor.map diagonalMap).f (-3)
        ((preliminaryEnlargement.inclusion.app originalComplex).f (-3) rawPoint) =
      (preliminaryEnlargement.inclusion.app originalComplex).f (-3) (2, 6) := by
  have h := congrArg
    (fun f : originalComplex ⟶ preliminaryEnlargement.functor.obj originalComplex => f.f (-3))
    (preliminaryEnlargement.inclusion.naturality diagonalMap)
  change diagonalMap.f (-3) ≫ (preliminaryEnlargement.inclusion.app originalComplex).f (-3) =
    (preliminaryEnlargement.inclusion.app originalComplex).f (-3) ≫
      (preliminaryEnlargement.functor.map diagonalMap).f (-3) at h
  have hlinear := congrArg
    (fun k : originalComplex.X (-3) ⟶
      (preliminaryEnlargement.functor.obj originalComplex).X (-3) => k.hom) h
  simp only [ModuleCat.hom_comp] at hlinear
  have hp := LinearMap.congr_fun hlinear rawPoint
  change ((preliminaryEnlargement.functor.map diagonalMap).f (-3)).hom
      (((preliminaryEnlargement.inclusion.app originalComplex).f (-3)).hom rawPoint) =
    ((preliminaryEnlargement.inclusion.app originalComplex).f (-3)).hom (2, 6)
  change ((preliminaryEnlargement.inclusion.app originalComplex).f (-3)).hom
      ((diagonalMap.f (-3)).hom rawPoint) =
    ((preliminaryEnlargement.functor.map diagonalMap).f (-3)).hom
      (((preliminaryEnlargement.inclusion.app originalComplex).f (-3)).hom rawPoint) at hp
  have hraw : (diagonalMap.f (-3)).hom rawPoint = (2, 6) := rfl
  rw [hraw] at hp
  exact hp.symm

example :
    (preliminaryEnlargement.inclusion.app originalComplex).f (-1) rawPoint ≠
      (preliminaryEnlargement.inclusion.app originalComplex).f (-1) (2, 6) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective
    ((preliminaryEnlargement.inclusion.app originalComplex).f (-1))).1
    (preliminaryEnlargement.mono_f originalComplex (-1))
  have hp : rawPoint = (2, 6) := hinj h
  have hfirst : (1 : ℤ) = 2 := congrArg Prod.fst hp
  norm_num at hfirst

/-- The native cocone on the identity of the integral singleton is the nonzero identity
disk, supported in adjacent degrees. It is an acyclic input independent of the original
two-sided zero-differential enlargement client. -/
def identityDisk : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  CochainComplex.mappingCocone
    (𝟙 ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)))

private theorem identityDisk_acyclic : identityDisk.Acyclic :=
  CochainComplex.acyclic_mappingCocone_id _

private theorem identityDisk_not_isZero : ¬ IsZero identityDisk := by
  intro hz
  let A := (CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  have hzero : IsZero (identityDisk.X 0) :=
    (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero hz
  have hin : (CochainComplex.mappingCocone.inl (𝟙 A)).v 0 0 (by omega) = 0 :=
    hzero.eq_of_tgt _ _
  have hid : 𝟙 (A.X 0) = 0 := by
    rw [← CochainComplex.mappingCocone.inl_v_fst_f (𝟙 A) 0, hin, zero_comp]
  have hA : IsZero (A.X 0) := (IsZero.iff_id_eq_zero _).2 hid
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    hA.of_iso (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have heq : (𝟙 (ModuleCat.of ℤ ℤ)) = 0 := hZ.eq_of_src _ _
  have hp := ConcreteCategory.congr_hom heq (1 : ℤ)
  norm_num at hp

/-- The nonzero acyclic identity disk contains a nonzero acyclic bounded-above subcomplex;
the returned degreewise subobject inequality uses the same canonical size-bound definition. -/
example :
    ∃ (N : CochainComplex (ModuleCat.{0} ℤ) ℤ) (f : N ⟶ identityDisk),
      Mono f ∧ ¬ IsZero N ∧ N.Acyclic ∧
        (∃ a : ℤ, ∀ n : ℤ, a < n → IsZero (N.X n)) ∧
        ∀ n : ℤ, Cardinal.mk (Shrink.{0} (Subobject (N.X n))) ≤
          CochainComplex.acyclicComplexSizeBound (C := ModuleCat.{0} ℤ) :=
  CochainComplex.exists_small_boundedAbove_acyclic_subcomplex identityDisk
    identityDisk_acyclic identityDisk_not_isZero

end CochainComplex.KInjectiveTests
