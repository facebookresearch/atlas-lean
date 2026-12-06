/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraProductBound

/-!
# Consumer tests for cofinite nilpotence bounds

An infinite family of dual-number algebras has exponent two. Replacing one factor
by an algebra with no internal nilpotence bound does not spoil injectivity.
-/

noncomputable section

open CategoryTheory CommAlgCat

private abbrev D := DualNumber ℤ
private abbrev factors (_ : ℕ) := CommAlgCat.of ℤ D
private abbrev ZFactors (n : ℕ) := CommAlgCat.of ℤ (ZMod (2 ^ (n + 1)))

private theorem dual_sq (d : D) (hd : IsNilpotent d) : d ^ 2 = 0 := by
  have h : d.fst = 0 := IsReduced.eq_zero _ (hd.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ))
  rw [pow_two]
  apply TrivSqZeroExt.ext
  · change d.fst * d.fst = 0
    rw [h, zero_mul]
  · change d.fst * d.snd + d.snd * d.fst = 0
    rw [h, zero_mul, mul_zero, zero_add]

example : Function.Injective (reductionPiMap factors) := by
  apply (reductionPiMap_injective_iff_finite_exceptional_indices factors).2
  refine ⟨2, Set.Finite.subset Set.finite_empty ?_⟩
  rintro i ⟨d, hd, hne⟩
  exact (hne (dual_sq d hd)).elim

private abbrev Large := (n : ℕ) → ZFactors n

private theorem two_pow_zero_iff (i n : ℕ) :
    (2 : ZMod (2 ^ (i + 1))) ^ n = 0 ↔ 2 ^ (i + 1) ∣ 2 ^ n := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    ZMod.natCast_eq_zero_iff (2 ^ n) (2 ^ (i + 1))

private theorem large_unbounded (n : ℕ) : ∃ a : Large, IsNilpotent a ∧ a ^ n ≠ 0 := by
  let a : Large := Pi.single n 2
  refine ⟨a, ⟨n + 1, funext fun i ↦ ?_⟩, ?_⟩
  · change (a i) ^ (n + 1) = 0
    dsimp only [a]
    by_cases h : i = n
    · subst i
      rw [Pi.single_eq_same]
      exact (two_pow_zero_iff n (n + 1)).2 dvd_rfl
    · rw [Pi.single_eq_of_ne h, zero_pow (Nat.succ_ne_zero n)]
  · intro h
    have hn := congrFun h n
    change (a n) ^ n = 0 at hn
    dsimp only [a] at hn
    rw [Pi.single_eq_same] at hn
    have hd := (two_pow_zero_iff n n).1 hn
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (Nat.lt_succ_self n)))
      (Nat.le_of_dvd (pow_pos (by decide : (0 : ℕ) < 2) _) hd)

private def withException : Option ℕ → CommAlgCat ℤ
  | none => CommAlgCat.of ℤ Large
  | some _ => CommAlgCat.of ℤ D

private theorem exceptional_two :
    nilpotenceExceptionalIndices withException 2 = ({none} : Set (Option ℕ)) := by
  apply Set.Subset.antisymm
  · rintro (i | i) ⟨d, hd, hne⟩
    · exact Set.mem_singleton _
    · exact (hne (dual_sq d hd)).elim
  · intro i hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    exact large_unbounded 2

example (n : ℕ) : none ∈ nilpotenceExceptionalIndices withException n :=
  large_unbounded n

example : Function.Injective (reductionPiMap withException) :=
  (reductionPiMap_injective_iff_finite_exceptional_indices withException).2
    ⟨2, exceptional_two.symm ▸ Set.finite_singleton none⟩

example (n : ℕ) : (nilpotenceExceptionalIndices ZFactors n).Infinite := by
  intro hn
  exact reductionPiMap_zmod_two_pow_not_injective
    ((reductionPiMap_injective_iff_finite_exceptional_indices ZFactors).2 ⟨n, hn⟩)
