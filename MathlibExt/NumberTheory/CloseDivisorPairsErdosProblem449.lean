/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pairs of close divisors (Erdős Problem 449)

`MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted.closeDivisorPairCount`
counts pairs of divisors satisfying the strict inequalities `d₁ < d₂ < 2 * d₁`.
`MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted.closeDivisorPairCountSmallAlmostAlways` (https://www.erdosproblems.com/449)
asserts that for every `ε > 0`, the set of `n` with `r(n) < ε τ(n)` has natural density one.

## Main results

`MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted.closeDivisorPairCountSmallAlmostAlways_refuted` (https://www.erdosproblems.com/449)
refutes this assertion: the pairs `(2 * d, 3 * d)` for divisors `d` of `m` show that every
multiple `6 * m` has at least one quarter as many close pairs as divisors. Below `6 * b`,
the small-ratio set for `ε = 1/4` therefore contains at most `5 * b` elements. If its natural
density exists, this bound caps it at `5/6 < 1`.

## References

* T. F. Bloom, Erdős Problems, Problem #449, https://www.erdosproblems.com/449.
* R. R. Hall and G. Tenenbaum, Divisors, Cambridge University Press (1988), Section 4.6.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #449, https://www.erdosproblems.com/449 (status
DISPROVED). UnsolvedMath record UM-30006879 (`EP-449`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

"Almost all" means natural density `1` (`Set.HasDensity`, MathlibExt). formal-conjectures has no
statement of this problem.
-/

/-- `r(n)`: the number of pairs of divisors `d₁ < d₂ < 2 d₁` of `n` (`r(0) = 0`, as `0` has no
divisors in Mathlib). -/
def closeDivisorPairCount (n : ℕ) : ℕ :=
  ((n.divisors ×ˢ n.divisors).filter fun p => p.1 < p.2 ∧ p.2 < 2 * p.1).card

/-- Erdős Problem 449: for every `ε > 0`, `r(n) < ε τ(n)` for almost all `n` (the set of such `n`
has natural density `1`). -/
def closeDivisorPairCountSmallAlmostAlways : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {n : ℕ | (closeDivisorPairCount n : ℝ) < ε * n.divisors.card}.HasDensity 1

private lemma card_divisors_le_four_mul_closeDivisorPairCount (m : ℕ) :
    (6 * m).divisors.card ≤ 4 * closeDivisorPairCount (6 * m) := by
  classical
  have hpairs : m.divisors.card ≤ closeDivisorPairCount (6 * m) := by
    unfold closeDivisorPairCount
    apply Finset.card_le_card_of_injOn (fun d => (2 * d, 3 * d))
    · intro d hd
      have hdm := Nat.dvd_of_mem_divisors hd
      have hm := Nat.ne_zero_of_mem_divisors hd
      have hdpos := Nat.pos_of_mem_divisors hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩, by omega, by omega⟩
      · exact (Nat.mul_dvd_mul_left 2 hdm).trans (by exact ⟨3, by omega⟩)
      · exact (Nat.mul_dvd_mul_left 3 hdm).trans (by exact ⟨2, by omega⟩)
    · intro a _ b _ hab
      have := congrArg Prod.fst hab
      dsimp at this
      omega
  calc
    (6 * m).divisors.card ≤ (6 : ℕ).divisors.card * m.divisors.card := by
      rw [Nat.divisors_mul]
      exact Finset.card_mul_le
    _ = 4 * m.divisors.card := by rw [show (6 : ℕ).divisors.card = 4 by decide]
    _ ≤ 4 * closeDivisorPairCount (6 * m) := Nat.mul_le_mul_left 4 hpairs

/--
Resolved false: for every `K > 0`, `r(n) > K τ(n)` on a set of positive density: by Cauchy–Schwarz
`r(n) + τ(n) ≥ τ(n)² / τ⁺(n)`, and the negative answer to Problem 448 makes the right side at least
`(K + 1) τ(n)` on such a set (Ford's observation on erdosproblems.com/449; Hall and Tenenbaum,
Divisors, Section 4.6, give the argument for an essentially identical problem). Source: T. F. Bloom,
Erdős Problems, Problem #449, https://www.erdosproblems.com/449 (status DISPROVED); resolution: K.
Ford's observation on erdosproblems.com/449, from the negative answer to Problem 448
(Erdős-Tenenbaum); R. R. Hall and G. Tenenbaum, Divisors (1988), Section 4.6, r(n) > K τ(n) on a set
of positive density, for every K > 0 (erdosproblems.com/449).
-/
public theorem closeDivisorPairCountSmallAlmostAlways_refuted :
    ¬ closeDivisorPairCountSmallAlmostAlways := by
  classical
  intro h
  let S : Set ℕ := {n | (closeDivisorPairCount n : ℝ) < (1 / 4 : ℝ) * n.divisors.card}
  have hS : S.HasDensity 1 := h (1 / 4) (by norm_num)
  have hexcluded (m : ℕ) : 6 * m ∉ S := by
    have hbound : ((6 * m).divisors.card : ℝ) ≤
        4 * (closeDivisorPairCount (6 * m) : ℝ) := by
      exact_mod_cast card_divisors_le_four_mul_closeDivisorPairCount m
    change ¬ (closeDivisorPairCount (6 * m) : ℝ) <
      (1 / 4 : ℝ) * (6 * m).divisors.card
    linarith
  have hcount (b : ℕ) : (S ∩ Set.Iio (6 * b)).ncard ≤ 5 * b := by
    let s := (Finset.range (6 * b)).filter fun n => n ∈ S
    let t := (Finset.range b).image fun n => 6 * n
    have hdisj : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro n hn ht
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ht
      exact hexcluded m (Finset.mem_filter.mp hn).2
    have hsub : s ∪ t ⊆ Finset.range (6 * b) := by
      intro n hn
      rcases Finset.mem_union.mp hn with hs | ht
      · exact (Finset.mem_filter.mp hs).1
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        simp only [Finset.mem_range] at hm ⊢
        omega
    have ht : t.card = b := by
      rw [Finset.card_image_of_injective _ (by intro a c h; dsimp at h; omega), Finset.card_range]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, ht, Finset.card_range] at hcard
    have heq : S ∩ Set.Iio (6 * b) = (s : Set ℕ) := by
      ext n
      simp [s, and_comm]
    rw [heq, Set.ncard_coe_finset]
    omega
  have hseq : Filter.Tendsto (fun b : ℕ => 6 * b) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun b => by dsimp; omega) Filter.tendsto_id
  have hlim := (Set.hasDensity_nat_iff.mp hS).comp hseq
  have hle : (1 : ℝ) ≤ 5 / 6 := by
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hpos : (0 : ℝ) < 6 * b := by positivity
    have hc : ((S ∩ Set.Iio (6 * b)).ncard : ℝ) ≤ 5 * (b : ℝ) := by
      exact_mod_cast hcount b
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    apply (div_le_iff₀ hpos).mpr
    linarith
  norm_num at hle

end MathlibExt.NumberTheory.CloseDivisorPairsErdosProblem449Wanted
