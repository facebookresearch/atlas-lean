/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Finiteness.Prod
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition

/-! # Tests for invariant-factor decomposition -/

open MathlibExt.LinearAlgebra.InvariantFactors

-- A field has only unit or zero scalars, so there can be no cyclic factors.
example : ∃ (r k : ℕ) (a : Fin k → ℚ), k = 0 ∧
    Nonempty ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin r → ℚ) × (∀ i, ℚ ⧸ Ideal.span ({a i} : Set ℚ))) := by
  obtain ⟨r, k, a, hne, hunit, _, e⟩ :=
    exists_invariantFactorDecomposition (R := ℚ) (Fin 2 → ℚ)
  have hk : k = 0 := by
    by_contra hk
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    exact hunit i (isUnit_iff_ne_zero.mpr (hne i))
  exact ⟨r, k, a, hk, e⟩

private abbrev ModInt (d : ℤ) := ℤ ⧸ Ideal.span ({d} : Set ℤ)

private theorem modulus_smul_eq_zero (d : ℤ) (x : ModInt d) : d • x = 0 := by
  let I := Ideal.span ({d} : Set ℤ)
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  change d • (I : Submodule ℤ ℤ).mkQ u = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Ideal.mem_span_singleton.mpr ⟨u, rfl⟩

-- A mixed module really requires both kinds of factors. An all-cyclic product would be killed
-- by the product of its moduli; an all-free product has no nonzero element killed by six.
example : ∃ (r k : ℕ) (a : Fin k → ℤ), 0 < r ∧ 0 < k ∧
    Nonempty ((ℤ × ModInt 6) ≃ₗ[ℤ] (Fin r → ℤ) × (∀ i, ModInt (a i))) := by
  obtain ⟨r, k, a, hne, _, _, ⟨e⟩⟩ :=
    exists_invariantFactorDecomposition (R := ℤ) (ℤ × ModInt 6)
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr => by
    subst r
    let d : ℤ := ∏ i, a i
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
    let x : ℤ × ModInt 6 := (1, 0)
    have hz : d • e x = 0 := by
      apply Prod.ext
      · funext i
        exact Fin.elim0 i
      · funext i
        change d • (e x).2 i = 0
        obtain ⟨c, hc⟩ : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
        rw [hc, mul_comm, mul_smul, modulus_smul_eq_zero, smul_zero]
    have hx : d • x = 0 := e.injective (by simpa only [map_smul, map_zero] using hz)
    apply hd
    simpa [x, smul_eq_mul] using congrArg Prod.fst hx
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    subst k
    let w : ModInt 6 := Ideal.Quotient.mk _ 1
    let x : ℤ × ModInt 6 := (0, w)
    have hx : (6 : ℤ) • x = 0 := by
      apply Prod.ext
      · simp [x]
      · exact modulus_smul_eq_zero 6 w
    have hz : (6 : ℤ) • e x = 0 := by rw [← map_smul, hx, map_zero]
    have he : e x = 0 := by
      apply Prod.ext
      · funext i
        have hv : (6 : ℤ) * (e x).1 i = 0 := congrFun (congrArg Prod.fst hz) i
        exact (mul_eq_zero.mp hv).resolve_left (by decide)
      · funext i
        exact Fin.elim0 i
    have hx0 : x = 0 := e.injective (he.trans (map_zero e).symm)
    have hw : w = 0 := congrArg Prod.snd hx0
    exact (by decide : ¬ (6 : ℤ) ∣ 1)
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hw))
  exact ⟨r, k, a, hr, hk, ⟨e⟩⟩
