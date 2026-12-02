/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.FormalGroup.LazardRing

open LazardRing

private noncomputable def toAdd : LazardRing.Ring →+* ℤ :=
  classify (FormalGroup.𝔾ₐ (R := ℤ)) inferInstance

private noncomputable def toMul : LazardRing.Ring →+* ℤ :=
  classify (FormalGroup.𝔾ₘ (R := ℤ)) inferInstance

private theorem add_XY : toAdd (generator (0, 0)) = 0 := by
  rw [toAdd, classify_generator]
  simp +decide [mixedCoeff, FormalGroup.𝔾ₐ, MvPowerSeries.X, MvPowerSeries.coeff_monomial]

private theorem mul_XY : toMul (generator (0, 0)) = 1 := by
  rw [toMul, classify_generator]
  simp +decide [mixedCoeff, FormalGroup.𝔾ₘ, MvPowerSeries.X,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial]

example : toAdd ≠ toMul := by
  intro h
  have he := DFunLike.congr_fun h (generator (0, 0))
  rw [add_XY, mul_XY] at he
  exact zero_ne_one he

example : generator (0, 0) ≠ 0 := by
  intro h
  have he := mul_XY
  rw [h, map_zero] at he
  exact zero_ne_one he

example {R : Type*} [CommRing R] (F : FormalGroup R) (hF : FormalGroup.IsComm F) :
    ∃! f : LazardRing.Ring →+* R, universal.map f = F := by
  refine ⟨classify F hF, map_classify F hF, ?_⟩
  intro f hf
  apply LazardRing.hom_ext
  intro p
  rw [classify_generator, ← hf, mixedCoeff_map_universal]
