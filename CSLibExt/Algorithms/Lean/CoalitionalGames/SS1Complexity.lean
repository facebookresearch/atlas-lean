/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.PartitionToSS1
public import CSLibExt.Computability.Complexity.Karp.PartitionComplete
public import CSLibExt.Computability.Complexity.Consequences

@[expose] public section

/-!
# SS1 as a canonical decision problem: what is proved and what is cited

SS1 (Matsui and Matsui 2001, §4) asks, for nonnegative integers `w₁ ≥ ⋯ ≥ wₙ` and the
strict-majority quota `q = ⌊(∑ wᵢ) / 2⌋ + 1`, whether the Shapley–Shubik power of player `n` is
positive. `ss1Dec` is SS1 as a decision problem on bitstrings, read with the repository's
canonical binary list decoder; a string that does not decode to a nonempty nonincreasing list is
rejected.

## Proved here

* `partitionFeasible_iff_isSS1Yes`: Matsui and Matsui's instance map, with zeros dropped and the
  numbers sorted so that the output is an SS1 instance, sends exactly the PARTITION
  yes-instances to SS1 yes-instances; an odd total goes to a fixed no-instance.
* `partitionDec_eq_ss1Dec_ss1Reduce`: on bitstrings, the canonical PARTITION decision problem
  `partitionDec` equals `ss1Dec` after the map `ss1Reduce`, on every input, malformed ones
  included.
* `ss1Dec_npHard_of_isPolyTime`: if `ss1Reduce` is polynomial-time computable in the canonical
  sense, then `ss1Dec` is NP-hard, from the repository's proof that PARTITION is NP-complete.
* `ss1Dec_mem_P_iff_of_isPolyTime`: if moreover `ss1Dec` is in NP, then `ss1Dec ∈ P ↔ P = NP`,
  by the generic `NPComplete.mem_P_iff_P_eq_NP`.

## Not proved here (pending obligations)

* `IsPolyTime ss1Reduce`: a canonical `FinTM2` machine computing the map (decode, drop zeros,
  sort, append `1`, re-encode) in polynomial time.
* `ss1Dec ∈ NP`: a canonical polynomial-time verifier. The swing checker `swingCheck` and its
  counted-event bound are the arithmetic content; the machine and encoding are not built.

Matsui and Matsui's Theorem 3 ("SS1 is NP-complete") is a cited literature result about SS1 as an
abstract decision problem. It does not discharge these two obligations, which concern this
repository's encoding `ss1Dec`, map `ss1Reduce` and canonical classes: they remain open here.
Whether P = NP is open.
-/

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset
open MetaMathlibExt MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

/-- **SS1 yes-instances.** A nonempty nonincreasing list of weights in whose game with the
strict-majority quota the last player has positive Shapley–Shubik power. -/
def IsSS1Yes (w : List ℕ) : Prop :=
  ∃ h : 0 < w.length, w.Pairwise (· ≥ ·) ∧
    0 < shapleyFormula (weightedGame w.get (majorityQuota w) (majorityQuota_pos w))
      ⟨w.length - 1, by omega⟩

open Classical in
/-- **SS1 as a canonical decision problem.** Bad framing rejects. -/
noncomputable def ss1Dec : DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := List ℕ) x with
  | some w => decide (IsSS1Yes w)
  | none => false

/-- **The SS1 instance of a PARTITION instance.** For an even total, drop the zeros, sort the
rest into nonincreasing order and append a voter of weight `1`; for an odd total, the fixed
no-instance `[2, 1]`. -/
def partitionToSS1 (a : List ℕ) : List ℕ :=
  if Even a.sum then ss1Weights ((a.filter (· ≠ 0)).mergeSort fun x y => decide (y ≤ x))
  else ss1Weights [2]

/-- **The reduction on bitstrings.** Malformed input goes to the fixed no-instance. -/
def ss1Reduce (x : List Bool) : List Bool :=
  match BitstringEncoding.bitDecode (α := List ℕ) x with
  | some a => BitstringEncoding.bitEncode (partitionToSS1 a)
  | none => BitstringEncoding.bitEncode (ss1Weights [2])

theorem isSS1Yes_ss1Weights_iff (b : List ℕ) (hs : b.Pairwise (· ≥ ·)) (hp : ∀ x ∈ b, 1 ≤ x)
    (he : Even b.sum) :
    IsSS1Yes (ss1Weights b) ↔ ∃ ys : List ℕ, ys.Sublist b ∧ 2 * ys.sum = b.sum := by
  rw [← shapleyFormula_ss1_pos_iff b he]
  have hlen : 0 < (ss1Weights b).length := by simp [ss1Weights]
  have hidx : (⟨(ss1Weights b).length - 1, by omega⟩ : Fin (ss1Weights b).length) =
      ss1Player b := by
    ext
    simp [ss1Weights, ss1Player]
  constructor
  · rintro ⟨_, _, hpos⟩
    rwa [hidx] at hpos
  · intro hpos
    exact ⟨hlen, ss1Weights_sorted b hs hp, by rwa [hidx]⟩

private theorem sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : x = 0
    · rw [ite_eq_right (by simp [hx]), ih, List.sum_cons, hx, Nat.zero_add]
    · rw [ite_eq_left (by simpa using hx), List.sum_cons, List.sum_cons, ih]

private theorem half_sublist_iff_sorted (a : List ℕ) :
    (∃ s : List ℕ, s.Sublist a ∧ s.sum * 2 = a.sum) ↔
      ∃ ys : List ℕ, ys.Sublist ((a.filter (· ≠ 0)).mergeSort fun x y => decide (y ≤ x)) ∧
        2 * ys.sum = ((a.filter (· ≠ 0)).mergeSort fun x y => decide (y ≤ x)).sum := by
  have hperm := List.mergeSort_perm (a.filter (· ≠ 0)) fun x y => decide (y ≤ x)
  rw [hperm.sum_eq, sum_filter_ne_zero]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨s', hs'p, hs's⟩ := List.exists_perm_sublist (hs.filter (· ≠ 0)) hperm.symm
    refine ⟨s', hs's, ?_⟩
    rw [hs'p.sum_eq, sum_filter_ne_zero]
    omega
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨s', hs'p, hs's⟩ := List.exists_perm_sublist hs hperm
    refine ⟨s', hs's.trans List.filter_sublist, ?_⟩
    rw [hs'p.sum_eq]
    omega

/-- **Correctness of the instance map.** A list `a` is a PARTITION yes-instance exactly when
`partitionToSS1 a` is an SS1 yes-instance. -/
theorem partitionFeasible_iff_isSS1Yes (a : List ℕ) :
    PartitionFeasible a ↔ IsSS1Yes (partitionToSS1 a) := by
  unfold partitionToSS1 PartitionFeasible
  split_ifs with he
  · set b := (a.filter (· ≠ 0)).mergeSort fun x y => decide (y ≤ x) with hb
    have hperm := List.mergeSort_perm (a.filter (· ≠ 0)) fun x y => decide (y ≤ x)
    have hs : b.Pairwise (· ≥ ·) := by
      have := List.pairwise_mergeSort (le := fun x y : ℕ => decide (y ≤ x))
        (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at *; omega)
        (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        (a.filter (· ≠ 0))
      exact this.imp fun h => by simpa using h
    have hp : ∀ x ∈ b, 1 ≤ x := by
      intro x hx
      have := (List.mem_filter.1 (hperm.subset hx)).2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    have hbe : Even b.sum := by rwa [hb, hperm.sum_eq, sum_filter_ne_zero]
    rw [isSS1Yes_ss1Weights_iff b hs hp hbe, half_sublist_iff_sorted]
  · rw [isSS1Yes_ss1Weights_iff [2] (by simp) (by simp) (by decide)]
    constructor
    · rintro ⟨s, -, hs⟩
      exact absurd ⟨s.sum, by omega⟩ he
    · rintro ⟨ys, hys, hsum⟩
      have : ∀ zs ∈ ([2] : List ℕ).sublists, 2 * zs.sum ≠ 2 := by decide
      exact absurd hsum (this ys (List.mem_sublists.2 hys))

theorem not_isSS1Yes_ss1Weights_two : ¬ IsSS1Yes (ss1Weights [2]) := by
  rw [isSS1Yes_ss1Weights_iff [2] (by simp) (by simp) (by decide)]
  rintro ⟨ys, hys, hsum⟩
  have : ∀ zs ∈ ([2] : List ℕ).sublists, 2 * zs.sum ≠ 2 := by decide
  exact this ys (List.mem_sublists.2 hys) hsum

/-- **The bitstring map preserves answers, on every input.** `partitionDec x = ss1Dec (ss1Reduce x)`
for every bitstring `x`, malformed ones included. -/
theorem partitionDec_eq_ss1Dec_ss1Reduce (x : List Bool) :
    partitionDec x = ss1Dec (ss1Reduce x) := by
  classical
  unfold partitionDec ss1Dec ss1Reduce
  cases h : BitstringEncoding.bitDecode (α := List ℕ) x with
  | none =>
    simp only [BitstringEncoding.bitDecode_bitEncode]
    simp [not_isSS1Yes_ss1Weights_two]
  | some a =>
    simp only [BitstringEncoding.bitDecode_bitEncode]
    exact decide_eq_decide.2 (partitionFeasible_iff_isSS1Yes a)

/-- **Conditional NP-hardness of SS1.** If the instance map is polynomial-time computable on
canonical encodings, SS1 is NP-hard, by reduction from PARTITION. -/
theorem ss1Dec_npHard_of_isPolyTime (h : IsPolyTime ss1Reduce) : NPHard ss1Dec :=
  NPHard.of_polyManyOneRed (fun A hA => partition_npComplete.2 A hA)
    ⟨ss1Reduce, h, partitionDec_eq_ss1Dec_ss1Reduce⟩

/-- **SS1 is in P exactly when P = NP**, given the two pending obligations: a polynomial-time
machine for the instance map and SS1's membership in NP. -/
theorem ss1Dec_mem_P_iff_of_isPolyTime (h : IsPolyTime ss1Reduce) (hNP : ss1Dec ∈ NP) :
    ss1Dec ∈ P ↔ P = NP :=
  (NPComplete.mk hNP (ss1Dec_npHard_of_isPolyTime h)).mem_P_iff_P_eq_NP

/-- **One direction needs only the map**: a polynomial-time decider for SS1 would give P = NP
once the instance map is polynomial-time computable. -/
theorem P_eq_NP_of_ss1Dec_mem_P (h : IsPolyTime ss1Reduce) (hP : ss1Dec ∈ P) : P = NP :=
  Set.Subset.antisymm P_subset_NP ((ss1Dec_npHard_of_isPolyTime h).NP_subset_P hP)

end Cslib.Algorithms.Lean.CoalitionalGames
