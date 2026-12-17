/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A random guess avoids the range of an expanding circuit

For a Boolean circuit `C : {0,1}ⁿ → {0,1}ᵐ` with `m > n`, at most `2ⁿ` of the `2ᵐ` strings lie
in the image of `C`, so a uniformly random `m`-bit string lies outside the image, and solves the
range avoidance instance `C`, with probability `1 - |Im(C)| / 2ᵐ ≥ 1/2`.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
  Polynomial Hierarchy* (Theorem 7 and its proof, p. 44:9)][kleinberg2021total]
* [S. Ghentiyala, Z. Li and N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP*
  (Section 1, p. 1)][ghentiyala2025range]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits

variable {σ : Signature.{0}} (ι : Interpretation σ Bool) {n m : ℕ}

/-- **A random guess solves range avoidance with probability at least `1/2`.** For a Boolean
circuit `C` with `n` inputs and `m > n` outputs, the strings `y ∈ {0,1}ᵐ` outside the image of `C`
number `2ᵐ - |Im(C)|`, and at least half of all `m`-bit strings are among them: a uniformly random
`y` avoids the image with probability `1 - |Im(C)| / 2ᵐ ≥ 1/2`.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (proof of Theorem 7, p. 44:9: a random element lies in the range with
probability at most M / N)][kleinberg2021total]; [S. Ghentiyala, Z. Li and N. Stephens-Davidowitz,
*Range avoidance, Arthur-Merlin, and TFNP* (Section 1, p. 1: a random element is a solution with
probability 1 − |Im(C)|/2^{n+1} ≥ 1/2)][ghentiyala2025range]. -/
theorem random_guess_avoids (C : Circuit σ n m) (h : n < m) :
    {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard = 2 ^ m - (Set.range (C.eval ι)).ncard ∧
      2 ^ m ≤ 2 * {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard ∧
      ({y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard : ℚ) / 2 ^ m =
          1 - ((Set.range (C.eval ι)).ncard : ℚ) / 2 ^ m ∧
        (1 : ℚ) / 2 ≤ ({y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard : ℚ) / 2 ^ m := by
  have hcompl : {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y} = (Set.range (C.eval ι))ᶜ := by
    ext y
    simp
  have hcard : Nat.card (Fin m → Bool) = 2 ^ m := by simp
  have hsum := Set.ncard_add_ncard_compl (Set.range (C.eval ι))
  rw [hcard, ← hcompl] at hsum
  have hrange : (Set.range (C.eval ι)).ncard ≤ 2 ^ n := by
    calc (Set.range (C.eval ι)).ncard = (C.eval ι '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n → Bool)).ncard := Set.ncard_image_le
      _ = 2 ^ n := by simp [Set.ncard_univ]
  have hpow : 2 * 2 ^ n ≤ 2 ^ m := by
    calc 2 * 2 ^ n = 2 ^ (n + 1) := (pow_succ' 2 n).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
  have h1 : {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard =
      2 ^ m - (Set.range (C.eval ι)).ncard := by omega
  have h2 : 2 ^ m ≤ 2 * {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard := by omega
  refine ⟨h1, h2, ?_, ?_⟩
  · have hq : ({y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard : ℚ) =
        2 ^ m - ((Set.range (C.eval ι)).ncard : ℚ) := by
      have : (((Set.range (C.eval ι)).ncard + {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard :
          ℕ) : ℚ) = ((2 ^ m : ℕ) : ℚ) := by rw [hsum]
      push_cast at this
      linarith
    rw [hq, sub_div, div_self (by positivity)]
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : ((2 ^ m : ℕ) : ℚ) ≤ ((2 * {y : Fin m → Bool | ∀ x, C.eval ι x ≠ y}.ncard : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at this
    linarith

end Cslib.RangeAvoidanceWanted
