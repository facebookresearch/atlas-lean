/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DedekindDomain.TorsionFreeProjective
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

open NumberField

/-! Tests for `MathlibExt.RingTheory.DedekindDomain.TorsionFreeProjective`. -/

-- The hypothesis in elementwise form: `r • m = 0` implies `r = 0` or `m = 0`.
example (R M : Type*) [CommRing R] [IsDedekindDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (h : ∀ (r : R) (m : M), r • m = 0 → r = 0 ∨ m = 0) :
    Module.Projective R M :=
  haveI := Module.isTorsionFree_iff_smul_eq_zero.mpr h
  Module.projective_of_isDedekindDomain_of_isTorsionFree R M

-- Every ideal of the ring of integers of a number field is a projective module.
example (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) : Module.Projective (𝓞 K) I :=
  Module.projective_of_isDedekindDomain_of_isTorsionFree _ _

-- A finitely generated torsion-free module over `ℤ`, such as `ℤ × ℤ`, is projective.
example : Module.Projective ℤ (ℤ × ℤ) :=
  Module.projective_of_isDedekindDomain_of_isTorsionFree _ _

end
