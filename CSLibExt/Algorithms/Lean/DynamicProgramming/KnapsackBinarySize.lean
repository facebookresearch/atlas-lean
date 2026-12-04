/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack
public import MathlibExt.Computability.BinaryNatEncoding
public import Cslib.Foundations.Data.Nat.PolynomialBound
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Binary input length versus dense knapsack table size

We encode a capacity and an explicit list of (weight, value) pairs using the existing framed
binary codecs. Even with one fixed item, the table-cell and reconstruction count of `solve`
is not bounded by a polynomial in that word length. This is about this implementation, not a
lower bound for all knapsack algorithms. The same binary numeral can describe the length of a
succinct constant word whose explicit materialization is exponentially longer.

Sources: Dasgupta, Papadimitriou and Vazirani, *Algorithms*, §6.4; Williamson and Shmoys,
*The Design of Approximation Algorithms*, §3.1 (pseudopolynomial time).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TimeM.Knapsack

open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- The course wire format: capacity first, then the explicit list of weight/value pairs.
The product codec delimits its first component and the list codec delimits each entry. -/
def encodeInstance (items : List Item) (capacity : ℕ) : List Bool :=
  bitEncode (capacity, items.map fun i => (i.weight, i.value))

/-- Reading back the capacity and the ordered item data recovers their original values. -/
theorem decode_encodeInstance (items : List Item) (capacity : ℕ) :
    bitDecode (encodeInstance items capacity) =
      some (capacity, items.map fun i => (i.weight, i.value)) :=
  bitDecode_bitEncode _

/-- With a single unit item, doubling the capacity adds just two bits to the framed input. -/
theorem length_encodeInstance_unit_pow (k : ℕ) :
    (encodeInstance [⟨1, 1⟩] (2 ^ k)).length = 2 * k + 12 := by
  change (delimit (Computability.encodeNat (2 ^ k)) ++ _).length = _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat, Nat.size_pow]
  change 2 * (k + 1) + 1 + 9 = _
  omega

/-- Reading a binary run count is not expanding the run. For count `2^k`, the numeral has
`k+1` bits, while materializing the indicated constant word takes `2^k` output positions. -/
theorem binary_run_lengths (b : Bool) (k : ℕ) :
    (Computability.encodeNat (2 ^ k)).length = k + 1 ∧
      (List.replicate (2 ^ k) b).length = 2 ^ k := by
  simp [BinaryNatEncoding.length_encodeNat, Nat.size_pow]

/-- For the singleton unit item at capacity `2^k`, the table computes `2^k+1` cells and
inspects one row to reconstruct the solution. -/
theorem solve_time_unit_pow (k : ℕ) :
    (solve [⟨1, 1⟩] (2 ^ k)).time = 2 ^ k + 2 := by simp [solve_time, Nat.add_assoc]

private theorem eventually_mul_pow_lt_two_pow (C d : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, C * k ^ d < 2 ^ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    (C : ℝ)
  have h0 : Filter.Tendsto (fun k : ℕ => (C : ℝ) * ((k : ℝ) ^ d / 2 ^ k))
      Filter.atTop (nhds 0) := by simpa using h
  filter_upwards [h0.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with k hk
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hk
  exact_mod_cast hk

/-- No polynomially bounded function of the encoded length bounds the counted execution of
this dense DP on every instance. The failure already occurs on the one-item family. -/
theorem not_polynomiallyBounded_solve_time :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧ ∀ (items : List Item) (W : ℕ),
        (solve items W).time ≤ f (encodeInstance items W).length := by
  rintro ⟨f, hf, htime⟩
  obtain ⟨c, d, hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  obtain ⟨k, hk, hlarge⟩ := (Filter.eventually_ge_atTop 1 |>.and
    (eventually_mul_pow_lt_two_pow (c * 15 ^ d) d)).exists
  have ht := (htime [⟨1, 1⟩] (2 ^ k)).trans (hbound _)
  rw [solve_time_unit_pow, length_encodeInstance_unit_pow] at ht
  have hsize : 2 * k + 12 + 1 ≤ 15 * k := by omega
  have hu := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
  rw [mul_pow, ← Nat.mul_assoc] at hu
  omega

end Cslib.Algorithms.Lean.TimeM.Knapsack
