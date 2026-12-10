/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

/-!
# Consecutive terms with small least common multiple

`MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted.lcmCount` counts indices
whose consecutive terms have least common multiple at most a given natural number.
`MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted.lcmCountSqrtBound` states
that this count is bounded by a constant times the square root for every strictly increasing
sequence of positive integers. The proof bounds reciprocal gaps and telescopes their sum.

## Main results

* `MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted.lcmCountSqrtBound_holds`
  proves the bound, with constant `2`.

Source: T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440.
P. Erdős and E. Szemerédi, Remarks on a problem of the American Mathematical Monthly,
Mat. Lapok (1980), 121–124.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted

/-- `A(x)`: the number of indices `i` with `lcm(a i, a (i + 1)) ≤ x`, as `Set.ncard` (so `0` if
there are infinitely many). Known, not proved here: there are finitely many when `a` is strictly
increasing. -/
noncomputable def lcmCount (a : ℕ → ℕ) (x : ℕ) : ℕ :=
  {i : ℕ | Nat.lcm (a i) (a (i + 1)) ≤ x}.ncard

/-- Erdős Problem 440, first question: `A(x) ≪ x^(1/2)` for every infinite set
`A = {a 0 < a 1 < ⋯}` of positive integers. -/
def lcmCountSqrtBound : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → (∀ i, 0 < a i) →
    ∃ C : ℝ, ∀ x : ℕ, (lcmCount a x : ℝ) ≤ C * Real.sqrt x

private theorem index_add_one_le (a : ℕ → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (i : ℕ) : i + 1 ≤ a i := by
  have h := ha.add_le_nat i 0
  have hzero := hp 0
  simp only [Nat.add_zero] at h
  omega

private theorem qualifying_index_lt (a : ℕ → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (x i : ℕ) (hi : Nat.lcm (a i) (a (i + 1)) ≤ x) : i < x := by
  have h := Nat.le_lcm_right (a (i + 1)) (hp i)
  have h' := index_add_one_le a ha hp (i + 1)
  omega

private theorem reciprocal_gap (u v x : ℕ) (hu : 0 < u) (huv : u < v)
    (hx : Nat.lcm u v ≤ x) : 1 ≤ (x : ℝ) * (1 / (u : ℝ) - 1 / (v : ℝ)) := by
  have hg : Nat.gcd u v ≤ v - u :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt huv)
      (Nat.dvd_sub (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left u v))
  have hprod : u * v ≤ (v - u) * x := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul hg hx
  have hreal : (u : ℝ) * (v : ℝ) ≤ ((v : ℝ) - (u : ℝ)) * (x : ℝ) := by
    have hcast : (u : ℝ) * (v : ℝ) ≤ ((v - u : ℕ) : ℝ) * (x : ℝ) := by
      exact_mod_cast hprod
    simpa only [Nat.cast_sub huv.le] using hcast
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast (hu.trans huv)
  calc
    1 ≤ ((x : ℝ) * ((v : ℝ) - (u : ℝ))) / ((u : ℝ) * (v : ℝ)) :=
      (le_div_iff₀ (mul_pos hu' hv')).2 (by nlinarith)
    _ = (x : ℝ) * (1 / (u : ℝ) - 1 / (v : ℝ)) := by
      field_simp

private theorem count_square_le (a : ℕ → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (x : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, Nat.lcm (a i) (a (i + 1)) ≤ x) :
    (s.card : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by
  let k := s.card / 2
  let t := s.filter (fun i => k ≤ i)
  have hsx : s ⊆ Finset.range x := by
    intro i hi
    exact Finset.mem_range.mpr (qualifying_index_lt a ha hp x i (hs i hi))
  have hcard : s.card ≤ x := by
    simpa only [Finset.card_range] using Finset.card_le_card hsx
  have hkx : k ≤ x := (Nat.div_le_self s.card 2).trans hcard
  have hearly : (s.filter (fun i => i < k)).card ≤ k := by
    calc
      _ ≤ (Finset.range k).card := Finset.card_le_card (by
        intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      _ = k := Finset.card_range k
  have hsplit : (s.filter (fun i => i < k)).card + t.card = s.card := by
    simpa only [not_lt] using s.card_filter_add_card_filter_not (fun i => i < k)
  have hn : (s.card : ℝ) ≤ (k : ℝ) + (t.card : ℝ) := by
    exact_mod_cast (show s.card ≤ k + t.card by omega)
  have hgap (i : ℕ) : 0 ≤ 1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ) := by
    have hi : (0 : ℝ) < a i := by exact_mod_cast hp i
    have hij : (a i : ℝ) ≤ a (i + 1) := by exact_mod_cast ha.monotone (Nat.le_succ i)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hi hij)
  have htk : t ⊆ Finset.Ico k x := by
    intro i hi
    obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Ico.mpr ⟨hik, Finset.mem_range.mp (hsx his)⟩
  have hsum : ∑ i ∈ t, (1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ)) ≤
      1 / ((k : ℝ) + 1) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico k x, (1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg htk (fun i _ _ => hgap i)
      _ = 1 / (a k : ℝ) - 1 / (a x : ℝ) := by
        simpa only [neg_sub_neg] using
          Finset.sum_Ico_sub (fun i => -(1 / (a i : ℝ))) hkx
      _ ≤ 1 / (a k : ℝ) := sub_le_self _ (by positivity)
      _ ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
        exact_mod_cast index_add_one_le a ha hp k)
  have htail : (t.card : ℝ) ≤ (x : ℝ) / ((k : ℝ) + 1) := by
    calc
      _ = ∑ i ∈ t, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ t, (x : ℝ) * (1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ)) :=
        Finset.sum_le_sum (fun i hi => reciprocal_gap (a i) (a (i + 1)) x
          (hp i) (ha (Nat.lt_succ_self i)) (hs i (Finset.mem_filter.mp hi).1))
      _ = (x : ℝ) * ∑ i ∈ t, (1 / (a i : ℝ) - 1 / (a (i + 1) : ℝ)) :=
        (Finset.mul_sum ..).symm
      _ ≤ (x : ℝ) * (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg x)
      _ = (x : ℝ) / ((k : ℝ) + 1) := by ring
  have htail' : (t.card : ℝ) * ((k : ℝ) + 1) ≤ (x : ℝ) :=
    (le_div_iff₀ (by positivity)).mp htail
  have hbound : ((s.card : ℝ) - (k : ℝ)) * ((k : ℝ) + 1) ≤ (x : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
  have hcases : s.card = 2 * k ∨ s.card = 2 * k + 1 := by
    have hm := Nat.mod_lt s.card (show 0 < 2 by decide)
    have hd := Nat.div_add_mod s.card 2
    omega
  rcases hcases with h | h
  · have h' : (s.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast h
    nlinarith
  · have h' : (s.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast h
    nlinarith

/-- **Consecutive terms with small least common multiple are at most of order the square root.**
For every strictly increasing sequence $a_0 < a_1 < \cdots$ of positive integers there is a real
$C$ with $A(x) \le C\sqrt{x}$ for every natural number $x$, where $A(x)$ is the number of
indices $i$ with $\operatorname{lcm}(a_i, a_{i+1}) \le x$.

This resolves [Erdős Problem 440, first question](lcm-count-sqrt-bound.md), the statement
recorded as a proposition, in the affirmative; the resolution is due to Erdős and Szemerédi
(1980), cited under Sources.

Source: T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440.

Source: P. Erdős and E. Szemerédi, Remarks on a problem of the American Mathematical Monthly,
Mat. Lapok (1980), 121–124. -/
public theorem lcmCountSqrtBound_holds : lcmCountSqrtBound := by
  intro a ha hp
  refine ⟨2, fun x => ?_⟩
  let s := (Finset.range x).filter (fun i => Nat.lcm (a i) (a (i + 1)) ≤ x)
  have hset : {i : ℕ | Nat.lcm (a i) (a (i + 1)) ≤ x} = (s : Set ℕ) := by
    ext i
    change Nat.lcm (a i) (a (i + 1)) ≤ x ↔
      i ∈ (Finset.range x).filter (fun j => Nat.lcm (a j) (a (j + 1)) ≤ x)
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hi => ⟨qualifying_index_lt a ha hp x i hi, hi⟩, fun hi => hi.2⟩
  have hsq := count_square_le a ha hp x s (fun i hi => (Finset.mem_filter.mp hi).2)
  have hroot : (s.card : ℝ) / 2 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by nlinarith [hsq])
  rw [lcmCount, hset, Set.ncard_coe_finset]
  linarith

end MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted
