/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Bounds polynomial in the input length

The register bound of a log-space program is `2 ^ (c ⌊log₂ (n + 1)⌋ + c)` for inputs of length
`n`. A function `f : ℕ → ℕ` admits such a bound (`PolyBound f`) when
`f n ≤ 2 ^ (k (⌊log₂ (n + 1)⌋ + 1))` for some `k`; these functions are closed under sums and
products and contain the constants and the identity, and `b ^ g n` admits such a bound whenever
`g n ≤ k (⌊log₂ (n + 1)⌋ + 1)` (`LogBound g`), for instance `g n = ⌈log₂ (f n)⌉` with
`PolyBound f`.

## Main definitions

* `Cslib.Complexity.USTCON.Program.PolyBound`, `Cslib.Complexity.USTCON.Program.LogBound`.

## Main results

* `PolyBound.const`, `PolyBound.id`, `PolyBound.add`, `PolyBound.mul`, `PolyBound.of_le`,
  `PolyBound.pow`, `LogBound.clog`, `LogBound.polyBound`.
* `PolyBound.exists_le`: a bound of the form `2 ^ (c ⌊log₂ (n + 1)⌋ + c)`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

/-- **Bounds polynomial in the input length.** `f n ≤ 2 ^ (k (⌊log₂ (n + 1)⌋ + 1))` for some
`k` and all `n`. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ k, ∀ n, f n ≤ 2 ^ (k * (Nat.log 2 (n + 1) + 1))

/-- **Bounds logarithmic in the input length.** `g n ≤ k (⌊log₂ (n + 1)⌋ + 1)` for some `k` and
all `n`. -/
def LogBound (g : ℕ → ℕ) : Prop := ∃ k, ∀ n, g n ≤ k * (Nat.log 2 (n + 1) + 1)

namespace PolyBound

theorem of_le {f g : ℕ → ℕ} (hg : PolyBound g) (h : ∀ n, f n ≤ g n) : PolyBound f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, fun n => (h n).trans (hk n)⟩

theorem const (c : ℕ) : PolyBound fun _ => c := by
  refine ⟨c, fun n => ?_⟩
  calc c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ (c * (Nat.log 2 (n + 1) + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega))

theorem id : PolyBound fun n => n := by
  refine ⟨1, fun n => ?_⟩
  change n ≤ _
  rw [one_mul]
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1)
  omega

theorem add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun n => f n + g n := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l + 1, fun n => ?_⟩
  change f n + g n ≤ _
  have h1 : 2 ^ (k * (Nat.log 2 (n + 1) + 1)) ≤ 2 ^ ((k + l) * (Nat.log 2 (n + 1) + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have h2 : 2 ^ (l * (Nat.log 2 (n + 1) + 1)) ≤ 2 ^ ((k + l) * (Nat.log 2 (n + 1) + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have h3 : 2 * 2 ^ ((k + l) * (Nat.log 2 (n + 1) + 1)) ≤
      2 ^ ((k + l + 1) * (Nat.log 2 (n + 1) + 1)) := by
    rw [← pow_succ']
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [Nat.add_mul _ 1, one_mul]
    omega
  have := hk n
  have := hl n
  omega

theorem mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun n => f n * g n := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, fun n => ?_⟩
  calc f n * g n ≤ 2 ^ (k * (Nat.log 2 (n + 1) + 1)) * 2 ^ (l * (Nat.log 2 (n + 1) + 1)) :=
        Nat.mul_le_mul (hk n) (hl n)
    _ = 2 ^ ((k + l) * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_add, add_mul]

theorem pow_const {f : ℕ → ℕ} (hf : PolyBound f) (m : ℕ) : PolyBound fun n => f n ^ m := by
  induction m with
  | zero => simpa using const 1
  | succ m ih => simpa [pow_succ] using ih.mul hf

/-- **Exponentials of logarithmic bounds.** If `g` has a logarithmic bound, then `b ^ g n` has a
polynomial bound. -/
theorem pow (b : ℕ) {g : ℕ → ℕ} (hg : LogBound g) : PolyBound fun n => b ^ g n := by
  obtain ⟨k, hk⟩ := hg
  refine ⟨(Nat.log 2 b + 1) * k, fun n => ?_⟩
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

/-- **The form of the register bound.** A polynomial bound is at most
`2 ^ (c ⌊log₂ (n + 1)⌋ + c)` for some `c`. -/
theorem exists_le {f : ℕ → ℕ} (hf : PolyBound f) :
    ∃ c, ∀ n, f n ≤ 2 ^ (c * Nat.log 2 (n + 1) + c) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, fun n => (hk n).trans_eq (by ring_nf)⟩

end PolyBound

namespace LogBound

theorem of_le {f g : ℕ → ℕ} (hg : LogBound g) (h : ∀ n, f n ≤ g n) : LogBound f := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, fun n => (h n).trans (hk n)⟩

theorem const (c : ℕ) : LogBound fun _ => c :=
  ⟨c, fun n => Nat.le_mul_of_pos_right _ (by omega)⟩

theorem add {f g : ℕ → ℕ} (hf : LogBound f) (hg : LogBound g) : LogBound fun n => f n + g n := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨k + l, fun n => by rw [add_mul]; exact Nat.add_le_add (hk n) (hl n)⟩

theorem mul_left (c : ℕ) {f : ℕ → ℕ} (hf : LogBound f) : LogBound fun n => c * f n := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨c * k, fun n => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hk n)⟩

/-- **Binary logarithms of polynomial bounds.** If `f` has a polynomial bound, then
`⌈log₂ (f n)⌉` has a logarithmic bound. -/
theorem clog {f : ℕ → ℕ} (hf : PolyBound f) : LogBound fun n => Nat.clog 2 (f n) := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, fun n => Nat.clog_le_of_le_pow (hk n)⟩

/-- **Logarithmic bounds are polynomial bounds.** -/
theorem polyBound {g : ℕ → ℕ} (hg : LogBound g) : PolyBound g := by
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, fun n => (hk n).trans Nat.lt_two_pow_self.le⟩

end LogBound

end Cslib.Complexity.USTCON.Program
