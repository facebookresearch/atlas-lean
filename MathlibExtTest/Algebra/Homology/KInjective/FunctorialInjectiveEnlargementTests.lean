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
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
meta import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory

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

end CochainComplex.KInjectiveTests
