/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussWantzel
public import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Degree of a constructible real number

A constructible real number is algebraic over `ℚ`, and its simple intermediate field has
finite degree a power of two. The proof closes the real elements lying in extensions whose
rank divides a power of two under the constructibility operations. Allowing the base field
in this invariant to vary lets us adjoin the two operands of a binary operation in succession.

## References

* Joseph Lipman, *Notes and Exercises on Constructibility*, Purdue MA 553, Fall 2009,
  [p. 2, Theorem 2 and the following corollary](
  https://www.math.purdue.edu/~jlipman/553-F09/constructibility-notes.pdf).
* `MathlibExt.NumberTheory.GaussWantzel` supplies `IsConstructible`; its polygon proof also
  uses the quadratic-tower argument.
-/

namespace MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel

open IntermediateField Module Polynomial
open scoped IntermediateField

-- An invariant over all base fields allows extension by successive operands.
private def InTwoPowerExtension (x : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℝ],
    ∃ (K : IntermediateField F ℝ) (k : ℕ), x ∈ K ∧ finrank F K ∣ 2 ^ k

private theorem inTwoPowerExtension_combine {x y : ℝ} (hx : InTwoPowerExtension x)
    (hy : InTwoPowerExtension y) (F : Type) [Field F] [Algebra F ℝ] :
    ∃ (K : IntermediateField F ℝ) (k : ℕ), x ∈ K ∧ y ∈ K ∧ finrank F K ∣ 2 ^ k := by
  obtain ⟨K, k, hxK, hk⟩ := hx F
  obtain ⟨L, l, hyL, hl⟩ := hy K
  refine ⟨L.restrictScalars F, k + l, L.algebraMap_mem ⟨x, hxK⟩, hyL, ?_⟩
  change finrank F L ∣ 2 ^ (k + l)
  rw [pow_add, ← Module.finrank_mul_finrank F K L]
  exact mul_dvd_mul hk hl

-- For a negative radicand the real square root squares to zero instead.
private theorem inTwoPowerExtension_sqrt {x : ℝ} (hx : InTwoPowerExtension x) :
    InTwoPowerExtension (Real.sqrt x) := by
  intro F _ _
  obtain ⟨K, k, hxK, hk⟩ := hx F
  let a : K := ⟨max x 0, max_rec' (· ∈ K) hxK (zero_mem K)⟩
  let r := Real.sqrt x
  let p : K[X] := X ^ 2 - C a
  have hm : p.Monic := monic_X_pow_sub_C a (by decide)
  have hroot : aeval r p = 0 := by
    simpa [p, a, sub_eq_zero] using (Real.sq_sqrt' (x := x))
  have hr : IsIntegral K r := ⟨p, hm, hroot⟩
  have hd : finrank K K⟮r⟯ ∣ 2 := by
    rw [IntermediateField.adjoin.finrank hr]
    have hle := natDegree_le_of_dvd (minpoly.dvd K r hroot) hm.ne_zero
    have hdeg : p.natDegree = 2 := natDegree_X_pow_sub_C a
    rw [hdeg] at hle
    have hpos := minpoly.natDegree_pos hr
    interval_cases (minpoly K r).natDegree <;> decide
  refine ⟨K⟮r⟯.restrictScalars F, k + 1, mem_adjoin_simple_self K r, ?_⟩
  change finrank F K⟮r⟯ ∣ 2 ^ (k + 1)
  rw [pow_succ, ← Module.finrank_mul_finrank F K K⟮r⟯]
  exact mul_dvd_mul hk hd

private theorem inTwoPowerExtension_of_isConstructible {x : ℝ} (hx : IsConstructible x) :
    InTwoPowerExtension x := by
  induction hx with
  | base q =>
    intro F _ _
    refine ⟨⊥, 0, mem_bot.mpr ⟨(q : F), map_ratCast _ q⟩, ?_⟩
    rw [IntermediateField.finrank_bot, pow_zero]
  | add _ _ h₁ h₂ =>
    intro F _ _
    obtain ⟨K, k, ha, hb, hd⟩ := inTwoPowerExtension_combine h₁ h₂ F
    exact ⟨K, k, add_mem ha hb, hd⟩
  | neg _ h =>
    intro F _ _
    obtain ⟨K, k, hxK, hd⟩ := h F
    exact ⟨K, k, neg_mem hxK, hd⟩
  | mul _ _ h₁ h₂ =>
    intro F _ _
    obtain ⟨K, k, ha, hb, hd⟩ := inTwoPowerExtension_combine h₁ h₂ F
    exact ⟨K, k, mul_mem ha hb, hd⟩
  | inv _ h =>
    intro F _ _
    obtain ⟨K, k, hxK, hd⟩ := h F
    exact ⟨K, k, inv_mem hxK, hd⟩
  | sqrt _ h => exact inTwoPowerExtension_sqrt h

set_option linter.dupNamespace false in
/-- **Algebraicity and degree of a constructible real number.** If `x : ℝ` is constructible
from the rationals in the sense of `IsConstructible`, then it is algebraic over `ℚ` and the
smallest intermediate field `ℚ⟮x⟯` containing it has degree `2 ^ k` for some `k : ℕ`.
The exponent may be zero, as for rational `x`. The closure operations use Lean's total real
inverse (`0⁻¹ = 0`) and real square root (zero on nonpositive inputs). This is a necessary
condition for constructibility, not a converse.

See Joseph Lipman, *Notes and Exercises on Constructibility*, p. 2, Theorem 2 and its corollary. -/
public theorem IsConstructible.isAlgebraic_and_finrank_adjoin {x : ℝ}
    (hx : IsConstructible x) : IsAlgebraic ℚ x ∧ ∃ k : ℕ, finrank ℚ ℚ⟮x⟯ = 2 ^ k := by
  obtain ⟨K, n, hxK, hn⟩ := inTwoPowerExtension_of_isConstructible hx ℚ
  have hpow : (2 : ℕ) ^ n ≠ 0 := pow_ne_zero _ (by decide)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos
    (Nat.pos_of_ne_zero fun h ↦ hpow (Nat.zero_dvd.mp (h ▸ hn)))
  have hle : ℚ⟮x⟯ ≤ K := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxK)
  have hd := (finrank_dvd_of_le_right hle).trans hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨(isAlgebraic_algHom_iff K.val K.val.injective).2
    (IsAlgebraic.of_finite (R := ℚ) (⟨x, hxK⟩ : K)), k, hk⟩

end MathlibExt.NumberTheory.GaussWantzelWanted.NumberTheory.GaussWantzel
