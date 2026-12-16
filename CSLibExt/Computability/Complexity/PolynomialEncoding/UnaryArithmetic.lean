/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Unary multiplication and conversion to binary frames

Generated counts can be stored as unary words whose lengths are bounded by input parameters.
Multiplication repeats a verified count-copy and numerical encoding repeats a binary increment.
The two loops give actual machine-step bounds and restore all their work stacks.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function Computability MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/- Multiply the counts in slots 0 and 2 and add the product to slot 3. -/
def multiplyUnary (l : Fin 5 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (copy (l 2) (l 3) (l 4))

/- Multiplying unary counts has a verified bound in the sizes of the two counter words. -/
theorem multiplyUnary_run (l : Fin 5 ↪ K) (S : Store K) (n m p : ℕ)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = [])
    (h₂ : S (l 2) = cnt true m) (h₃ : S (l 3) = cnt true p) (h₄ : S (l 4) = []) :
    Works (multiplyUnary l) (n * (2 * m + 3) + n + 2) S
      (some ((), update S (l 3) (cnt true (n * m + p)))) := by
  have ne {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  let P (i : ℕ) (T : Store K) :=
    ∀ k, k ≠ l 0 → k ≠ l 1 → T k = update S (l 3) (cnt true (i * m + p)) k
  have hP (i : ℕ) (U T : Store K) (h : ∀ k, k ≠ l 0 → k ≠ l 1 → T k = U k) : P i U → P i T := by
    intro hU k h0 h1
    exact (h k h0 h1).trans (hU k h0 h1)
  have hb (i : ℕ) (_ : i < n) (T : Store K) (_ : T (l 0) = cnt true (n - 1 - i))
      (_ : T (l 1) = cnt true (i + 1)) (hP : P i T) :
      ∃ U, Works (copy (l 2) (l 3) (l 4)) (2 * m + 2) T (some ((), U)) ∧
        U (l 0) = T (l 0) ∧ U (l 1) = T (l 1) ∧ P (i + 1) U := by
    have ht₂ : T (l 2) = cnt true m := by
      rw [hP _ (ne (by decide)) (ne (by decide)), update_of_ne (ne (by decide)), h₂]
    have ht₃ : T (l 3) = cnt true (i * m + p) := by
      rw [hP _ (ne (by decide)) (ne (by decide)), update_self]
    have ht₄ : T (l 4) = [] := by
      rw [hP _ (ne (by decide)) (ne (by decide)), update_of_ne (ne (by decide)), h₄]
    let U := update T (l 3) (cnt true (m + (i * m + p)))
    refine ⟨U, addUnary_run _ _ _ (ne (by decide)) (ne (by decide)) (ne (by decide))
      T m (i * m + p) ht₂ ht₃ ht₄, update_of_ne (ne (by decide)) _ _,
      update_of_ne (ne (by decide)) _ _, ?_⟩
    intro k hk0 hk1
    by_cases hk : k = l 3
    · subst k
      have he : m + (i * m + p) = (i + 1) * m + p := by
        rw [Nat.add_mul, one_mul]
        omega
      simp only [U, update_self, he]
    · change update T (l 3) (cnt true (m + (i * m + p))) k = _
      rw [update_of_ne hk, update_of_ne hk]
      exact (hP k hk0 hk1).trans (update_of_ne hk _ _)
  have hinit : P 0 S := by
    intro k _ _
    rw [zero_mul, zero_add, ← h₃, update_eq_self]
  have hr := forUnary_run (l 0) (l 1) (ne (by decide)) (copy (l 2) (l 3) (l 4))
    n (2 * m + 2) P hP hb S h₀ h₁ hinit
  refine hr.weaken le_rfl (fun res T h => ?_)
  obtain ⟨rfl, ht₀, ht₁, hp⟩ := h
  apply congrArg (fun U : Store K => some ((), U))
  funext k
  by_cases h0 : k = l 0
  · subst k
    rw [ht₀, update_of_ne (ne (by decide)), h₀]
  by_cases h1 : k = l 1
  · subst k
    rw [ht₁, update_of_ne (ne (by decide)), h₁]
  exact hp k h0 h1

/- Read the unary count in slot 0 and write its raw canonical binary word in slot 2. -/
def unaryToBinary (l : Fin 4 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (bump (l 2) (l 3))

/- The bit width of a generated natural number is bounded by the length of its unary count. -/
theorem encodeNat_length_le_value (n : ℕ) : (encodeNat n).length ≤ n := by
  have hpow (n : ℕ) : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.mpr (hpow n)

/-- **Convert a generated unary count to its canonical binary word.**
Converting a generated unary count uses at most quadratic time in its original word size.
The raw canonical binary word is the only changed stack at exit.

Source: derived here. -/
theorem unaryToBinary_run (l : Fin 4 ↪ K) (S : Store K) (n : ℕ)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    Works (unaryToBinary l) (n * (2 * n + 3) + n + 2) S
      (some ((), update S (l 2) (encodeNat n))) := by
  have ne {i j : Fin 4} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  let P (i : ℕ) (T : Store K) :=
    ∀ k, k ≠ l 0 → k ≠ l 1 → T k = update S (l 2) (encodeNat i) k
  have hP (i : ℕ) (U T : Store K) (h : ∀ k, k ≠ l 0 → k ≠ l 1 → T k = U k) : P i U → P i T := by
    intro hU k hk0 hk1
    exact (h k hk0 hk1).trans (hU k hk0 hk1)
  have hb (i : ℕ) (hi : i < n) (T : Store K) (_ : T (l 0) = cnt true (n - 1 - i))
      (_ : T (l 1) = cnt true (i + 1)) (hP : P i T) :
      ∃ U, Works (bump (l 2) (l 3)) (2 * n + 2) T (some ((), U)) ∧
        U (l 0) = T (l 0) ∧ U (l 1) = T (l 1) ∧ P (i + 1) U := by
    have ht₂ : T (l 2) = encodeNat i := by
      rw [hP _ (ne (by decide)) (ne (by decide)), update_self]
    have ht₃ : T (l 3) = [] := by
      rw [hP _ (ne (by decide)) (ne (by decide)), update_of_ne (ne (by decide)), h₃]
    let U := update T (l 2) (encodeNat (i + 1))
    have h := bump_run (l 2) (l 3) (ne (by decide)) T ht₃
    rw [ht₂, BinarySucc.incBits_encodeNat] at h
    have hlen := encodeNat_length_le_value i
    refine ⟨U, h.mono (by omega), update_of_ne (ne (by decide)) _ _,
      update_of_ne (ne (by decide)) _ _, ?_⟩
    intro k hk0 hk1
    by_cases hk : k = l 2
    · subst k; simp [U]
    · change update T (l 2) (encodeNat (i + 1)) k = _
      rw [update_of_ne hk, update_of_ne hk]
      exact (hP k hk0 hk1).trans (update_of_ne hk _ _)
  have hinit : P 0 S := by
    intro k _ _
    change S k = update S (l 2) [] k
    rw [← h₂, update_eq_self]
  have hr := forUnary_run (l 0) (l 1) (ne (by decide)) (bump (l 2) (l 3))
    n (2 * n + 2) P hP hb S h₀ h₁ hinit
  refine hr.weaken le_rfl (fun res T h => ?_)
  obtain ⟨rfl, ht₀, ht₁, hp⟩ := h
  apply congrArg (fun U : Store K => some ((), U))
  funext k
  by_cases h0 : k = l 0
  · subst k; rw [ht₀, update_of_ne (ne (by decide)), h₀]
  by_cases h1 : k = l 1
  · subst k; rw [ht₁, update_of_ne (ne (by decide)), h₁]
  exact hp k h0 h1

end Cslib.Complexity.PolynomialEncoding.StackWords
