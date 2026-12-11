/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Register bounds polynomial in the input length

The register bound of a log-space program is `2 ^ (c ⌊log₂ (n + 1)⌋ + c)` for inputs of length
`n` (`Cslib.Complexity.LogReg.mem_LogSpace_of_exec`). This file connects such bounds with CSLib's
polynomial bounds (`Cslib.PolynomiallyBounded`, closed under constants, the identity, sums,
products and fixed powers by the lemmas of `CSLibExt.Foundations.Data.Nat.PolynomialBound`): a
function is polynomially bounded iff it is at most `2 ^ (k (⌊log₂ (n + 1)⌋ + 1))` for some `k`.
Exponents enter through logarithmic bounds (`LogBound g`: `g n ≤ k (⌊log₂ (n + 1)⌋ + 1)`):
`b ^ g n` is polynomially bounded when `g` has a logarithmic bound, for instance
`g n = ⌈log₂ (f n)⌉` with `f` polynomially bounded.

## Main definitions

* `Cslib.Complexity.LogReg.LogBound`: bounds logarithmic in the input length.

## Main results

* `Cslib.Complexity.LogReg.polynomiallyBounded_iff_le_two_pow`: polynomial bounds as powers of
  two.
* `LogBound.const`, `LogBound.add`, `LogBound.mul_left`, `LogBound.clog`,
  `LogBound.polynomiallyBounded`, `LogBound.pow`.
* `Cslib.PolynomiallyBounded.exists_le_two_pow_log`: a polynomial bound has the form
  `2 ^ (c ⌊log₂ (n + 1)⌋ + c)` of the register bound.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

/-- **Polynomial bounds as powers of two.** `f` is polynomially bounded iff
`f n ≤ 2 ^ (k (⌊log₂ (n + 1)⌋ + 1))` for some `k` and all `n`. -/
theorem polynomiallyBounded_iff_le_two_pow {f : ℕ → ℕ} :
    PolynomiallyBounded f ↔ ∃ k, ∀ n, f n ≤ 2 ^ (k * (Nat.log 2 (n + 1) + 1)) := by
  rw [polynomiallyBounded_iff_le]
  constructor
  · rintro ⟨c, d, hc⟩
    refine ⟨Nat.clog 2 c + d, fun n => (hc n).trans ?_⟩
    have h1 : c ≤ 2 ^ Nat.clog 2 c := Nat.le_pow_clog (by norm_num) c
    have h2 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
      (Nat.lt_pow_succ_log_self (by norm_num) _).le
    calc c * (n + 1) ^ d ≤ 2 ^ Nat.clog 2 c * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ (Nat.clog 2 c + (Nat.log 2 (n + 1) + 1) * d) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((Nat.clog 2 c + d) * (Nat.log 2 (n + 1) + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [show (Nat.clog 2 c + d) * (Nat.log 2 (n + 1) + 1) =
            Nat.clog 2 c * (Nat.log 2 (n + 1) + 1) + (Nat.log 2 (n + 1) + 1) * d by ring]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  · rintro ⟨k, hk⟩
    refine ⟨2 ^ k, k, fun n => (hk n).trans ?_⟩
    have h : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (k * (Nat.log 2 (n + 1) + 1)) = (2 * 2 ^ Nat.log 2 (n + 1)) ^ k := by ring
      _ ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) k
      _ = 2 ^ k * (n + 1) ^ k := mul_pow _ _ _

/-- **Bounds logarithmic in the input length.** `g n ≤ k (⌊log₂ (n + 1)⌋ + 1)` for some `k` and
all `n`. -/
def LogBound (g : ℕ → ℕ) : Prop := ∃ k, ∀ n, g n ≤ k * (Nat.log 2 (n + 1) + 1)

namespace LogBound

/-- **Constants have logarithmic bounds.** -/
theorem const (c : ℕ) : LogBound fun _ => c :=
  ⟨c, fun _ => Nat.le_mul_of_pos_right _ (by omega)⟩

/-- **Sums of logarithmic bounds.** If `f` and `g` have logarithmic bounds, so does
`fun n => f n + g n`. -/
theorem add {f g : ℕ → ℕ} (hf : LogBound f) (hg : LogBound g) : LogBound fun n => f n + g n := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨k + l, fun n => by rw [add_mul]; exact Nat.add_le_add (hk n) (hl n)⟩

/-- **Multiples of logarithmic bounds.** If `f` has a logarithmic bound, so does
`fun n => c * f n`. -/
theorem mul_left (c : ℕ) {f : ℕ → ℕ} (hf : LogBound f) : LogBound fun n => c * f n := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨c * k, fun n => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hk n)⟩

/-- **Binary logarithms of polynomial bounds.** If `f` is polynomially bounded, then
`⌈log₂ (f n)⌉` has a logarithmic bound. -/
theorem clog {f : ℕ → ℕ} (hf : PolynomiallyBounded f) : LogBound fun n => Nat.clog 2 (f n) := by
  obtain ⟨k, hk⟩ := polynomiallyBounded_iff_le_two_pow.1 hf
  exact ⟨k, fun n => Nat.clog_le_of_le_pow (hk n)⟩

/-- **Logarithmic bounds are polynomial bounds.** -/
theorem polynomiallyBounded {g : ℕ → ℕ} (hg : LogBound g) : PolynomiallyBounded g := by
  obtain ⟨k, hk⟩ := hg
  exact polynomiallyBounded_iff_le_two_pow.2 ⟨k, fun n => (hk n).trans Nat.lt_two_pow_self.le⟩

/-- **Exponentials of logarithmic bounds.** If `g` has a logarithmic bound, then `b ^ g n` is
polynomially bounded. -/
theorem pow (b : ℕ) {g : ℕ → ℕ} (hg : LogBound g) : PolynomiallyBounded fun n => b ^ g n := by
  obtain ⟨k, hk⟩ := hg
  refine polynomiallyBounded_iff_le_two_pow.2 ⟨(Nat.log 2 b + 1) * k, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos (g n) with h | h
    · simp [h, Nat.one_le_two_pow]
    · simp [zero_pow h.ne']
  calc b ^ g n ≤ (2 ^ (Nat.log 2 b + 1)) ^ g n :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) b).le _
    _ = 2 ^ ((Nat.log 2 b + 1) * g n) := by rw [← pow_mul]
    _ ≤ 2 ^ ((Nat.log 2 b + 1) * k * (Nat.log 2 (n + 1) + 1)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (hk n)

end LogBound

/-- **Polynomial bounds have the form of the register bound.** If `f` is polynomially bounded,
then `f n ≤ 2 ^ (c ⌊log₂ (n + 1)⌋ + c)` for some `c` and all `n`. -/
theorem _root_.Cslib.PolynomiallyBounded.exists_le_two_pow_log {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : ∃ c, ∀ n, f n ≤ 2 ^ (c * Nat.log 2 (n + 1) + c) := by
  obtain ⟨k, hk⟩ := polynomiallyBounded_iff_le_two_pow.1 hf
  exact ⟨k, fun n => (hk n).trans_eq (by ring_nf)⟩

end Cslib.Complexity.LogReg
