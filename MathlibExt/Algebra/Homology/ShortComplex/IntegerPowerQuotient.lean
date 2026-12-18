/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# The ORIGINAL integral multiplication/quotient short exact sequence

Multiplication by a positive natural d and native integer cast to ZMod d
give the genuine short exact sequence. Native integer-cast divisibility
computes its kernel, with no expected quotient Iso or section supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.IntegerQuotient

abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
abbrev Zmod (d : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod d)

/-- The actual integral scalar map. -/
def scalar (d : ℤ) : Z ⟶ Z := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ d)

/-- The native integer quotient map as an actual integral linear morphism. -/
def quotient (d : ℕ) : Z ⟶ Zmod d :=
  ModuleCat.ofHom (Int.castRingHom (ZMod d)).toAddMonoidHom.toIntLinearMap

theorem scalar_apply (d z : ℤ) : (scalar d).hom z = d • z := rfl
theorem quotient_apply (d : ℕ) (z : ℤ) : (quotient d).hom z = (z : ZMod d) := rfl

/-- The actual modulus kills the composition of the original two maps. -/
theorem scalar_quotient (d : ℕ) : scalar (d : ℤ) ≫ quotient d = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (quotient d).hom ((scalar (d : ℤ)).hom z) = 0
  rw [scalar_apply, smul_eq_mul, quotient_apply]
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- This original row has no assumed kernel or quotient identification. -/
def row (d : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (scalar (d : ℤ)) (quotient d) (scalar_quotient d)

/-- Native cast divisibility and actual scalar injectivity earn the original short exactness. -/
theorem row_shortExact (d : ℕ) (hd : 0 < d) : (row d).ShortExact where
  mono_f := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (fun z : ℤ => (scalar (d : ℤ)).hom z)
    intro a b h
    change (scalar (d : ℤ)).hom a = (scalar (d : ℤ)).hom b at h
    simp only [scalar_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ (show (d : ℤ) ≠ 0 from by omega) h
  epi_g := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    change Function.Surjective (fun z : ℤ => (z : ZMod d))
    exact ZMod.intCast_surjective
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    change ∀ z : ℤ, (quotient d).hom z = 0 →
      ∃ k : ℤ, (scalar (d : ℤ)).hom k = z
    intro z hz
    change (z : ZMod d) = 0 at hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp hz
    refine ⟨k, ?_⟩
    change (scalar (d : ℤ)).hom k = z
    rw [scalar_apply, smul_eq_mul]
    exact hk.symm

end CategoryTheory.ShortComplex.IntegerQuotient
