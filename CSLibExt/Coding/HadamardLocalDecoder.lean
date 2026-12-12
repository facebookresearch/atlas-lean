/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Hadamard
public import Mathlib.Probability.Distributions.Uniform

/-!
# Local decoding of the Hadamard code

To recover coordinate `i`, query the received word at a uniform seed `y` and at `y + eᵢ`.
Adding the answers cancels the contribution of `y` in an uncorrupted codeword. Translation is a
permutation, so a corrupt position can spoil at most two seeds, even though the queries are
not independent. Counting the successful seeds gives the uniform success probability.

Reference: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007
[web draft](https://theory.cs.princeton.edu/complexity/book.pdf), §17.6.1, pp. 337–338.
-/

@[expose] public section

namespace Cslib.CodingTheory.Hadamard

variable {m : ℕ}

/-- Read the received word at `y` and at `y` with coordinate `i` flipped, and add modulo two. -/
def localDecode (w : (Fin m → ZMod 2) → ZMod 2) (i : Fin m) (y : Fin m → ZMod 2) : ZMod 2 :=
  w y + w (y + Pi.single i 1)

/-- Every seed recovers the requested bit of an uncorrupted Hadamard codeword. -/
@[simp] theorem localDecode_encode (a : Fin m → ZMod 2) (i : Fin m) (y : Fin m → ZMod 2) :
    localDecode (encode a) i y = a i := by
  have hadd : encode a (y + Pi.single i 1) = encode a y + encode a (Pi.single i 1) := by
    simp only [encode_apply, dotProduct_add]
  rw [localDecode, hadd, CharTwo.add_cancel_left, encode_single_one]

open scoped Finset

/-- The number of seeds giving a wrong answer is at most twice the number of corrupt positions.
The error pattern is arbitrary: the two queried positions need not have independent errors. -/
theorem card_localDecode_ne_le (a : Fin m → ZMod 2) (w : (Fin m → ZMod 2) → ZMod 2) (i : Fin m) :
    #{y | localDecode w i y ≠ a i} ≤ 2 * hammingDist w (encode a) := by
  let e : Fin m → ZMod 2 := Pi.single i 1
  let err := fun y ↦ w y ≠ encode a y
  have hshift : #{y | err (y + e)} = #{y | err y} :=
    Finset.card_equiv (Equiv.addRight e) fun y ↦ by simp
  calc
    #{y | localDecode w i y ≠ a i} ≤ #{y | err y ∨ err (y + e)} := by
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      by_contra! h
      apply hy
      have h₁ : w y = encode a y := not_ne_iff.mp h.1
      have h₂ : w (y + e) = encode a (y + e) := not_ne_iff.mp h.2
      change w y + w (y + e) = a i
      rw [h₁, h₂]
      exact localDecode_encode a i y
    _ ≤ #{y | err y} + #{y | err (y + e)} := by
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    _ = 2 * hammingDist w (encode a) := by
      rw [hshift, two_mul]
      rfl

open MeasureTheory

/-- For a uniformly chosen seed, the probability of recovering `a i` is at least `1 - 2 * δ`
whenever the fraction of corrupt positions is at most `δ`. The count is normalized by the full
block length `2 ^ m`. A coordinate `i : Fin m` already requires a nonempty message. -/
theorem localDecode_success_ge (a : Fin m → ZMod 2) (w : (Fin m → ZMod 2) → ZMod 2) (i : Fin m)
    {δ : ℝ} (hdist : (hammingDist w (encode a) : ℝ) / 2 ^ m ≤ δ) :
    1 - 2 * δ ≤ (Measure.uniformOfFinset Finset.univ).real {y | localDecode w i y = a i} := by
  let good := fun y ↦ localDecode w i y = a i
  have hcount : #{y | good y} + #{y | ¬good y} = 2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_positions]
  have hbad : #{y | ¬good y} ≤ 2 * hammingDist w (encode a) := card_localDecode_ne_le a w i
  have htotal : (2 : ℝ) ^ m ≤ #{y | good y} + 2 * (hammingDist w (encode a) : ℝ) := by
    exact_mod_cast (hcount ▸ Nat.add_le_add_left hbad _ : 2 ^ m ≤ _)
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  rw [Measure.real_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Finset.card_univ, card_positions,
    Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ hpos]
  simp only [Set.mem_ofPred_eq]
  change (1 - 2 * δ) * 2 ^ m ≤ (#{y | good y} : ℝ)
  linarith [(div_le_iff₀ hpos).mp hdist]

/-- **Local decoding of the Hadamard code.** At relative distance at most `0 ≤ δ < 1/4` from
`encode a`, the two-query decoder recovers bit `a i` with probability at least `1 - 2 * δ`
under a uniform seed. This lower bound is strictly greater than one half. -/
theorem localDecode_of_lt_quarter (a : Fin m → ZMod 2) (w : (Fin m → ZMod 2) → ZMod 2)
    (i : Fin m) {δ : ℝ} (hδ : δ ∈ Set.Ico 0 (1 / 4))
    (hdist : (hammingDist w (encode a) : ℝ) / 2 ^ m ≤ δ) :
    1 / 2 < 1 - 2 * δ ∧
      1 - 2 * δ ≤ (Measure.uniformOfFinset Finset.univ).real {y | localDecode w i y = a i} :=
  ⟨by linarith [hδ.2], localDecode_success_ge a w i hdist⟩

end Cslib.CodingTheory.Hadamard
