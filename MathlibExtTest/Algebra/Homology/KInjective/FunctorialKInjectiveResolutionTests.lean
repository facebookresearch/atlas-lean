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

import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExtTest.Algebra.Homology.KInjective.UnboundedIntegerComplex
meta import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory

namespace CochainComplex.KInjectiveTests

def resolvedComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).obj originalComplex

def resolutionInclusion : originalComplex ⟶ resolvedComplex :=
  (kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).app originalComplex

example : resolvedComplex.IsKInjective := by
  dsimp only [resolvedComplex]
  infer_instance

example : QuasiIso resolutionInclusion :=
  (functorialKInjectiveResolution (ModuleCat.{0} ℤ)).quasiIso originalComplex

example (n : ℤ) : Injective (resolvedComplex.X n) := by
  dsimp only [resolvedComplex]
  infer_instance

example :
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4
        (resolutionInclusion.f 4 rawPoint) = resolutionInclusion.f 4 (2, 6) := by
  have h := congrArg (fun f : originalComplex ⟶ resolvedComplex => f.f 4)
    ((kInjectiveResolutionInclusion (ModuleCat.{0} ℤ)).naturality diagonalMap)
  change diagonalMap.f 4 ≫ resolutionInclusion.f 4 = resolutionInclusion.f 4 ≫
    ((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4 at h
  have hlinear := congrArg
    (fun k : originalComplex.X 4 ⟶ resolvedComplex.X 4 => k.hom) h
  simp only [ModuleCat.hom_comp] at hlinear
  have hp := LinearMap.congr_fun hlinear rawPoint
  change (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
    ((resolutionInclusion.f 4).hom rawPoint) = (resolutionInclusion.f 4).hom (2, 6)
  change (resolutionInclusion.f 4).hom ((diagonalMap.f 4).hom rawPoint) =
    (((kInjectiveResolutionFunctor (ModuleCat.{0} ℤ)).map diagonalMap).f 4).hom
      ((resolutionInclusion.f 4).hom rawPoint) at hp
  have hraw : (diagonalMap.f 4).hom rawPoint = (2, 6) := rfl
  rw [hraw] at hp
  exact hp.symm

example : resolutionInclusion.f 2 rawPoint ≠ resolutionInclusion.f 2 (2, 6) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective (resolutionInclusion.f 2)).1
    (kInjectiveResolutionInclusion_f_mono (ModuleCat.{0} ℤ) originalComplex 2)
  have hp : rawPoint = (2, 6) := hinj h
  have hfirst : (1 : ℤ) = 2 := congrArg Prod.fst hp
  norm_num at hfirst

end CochainComplex.KInjectiveTests
