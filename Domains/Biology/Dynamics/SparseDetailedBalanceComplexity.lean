/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SparseDetailedBalance
public import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary complexity of the two-receiver sparse detailed-balance family

An instance is a binary list of supplier loads. Zero loads are omitted; exponents, kinetic
coefficients, the unit steady state and the edge budget are determined by this list. This
special-family encoding does not charge for an arbitrary real-number oracle. Correctness
of the reduction is the graph cut and rate construction in `partition_iff_sparse_detailed`.

Sources: Szederkényi–Hangos, arXiv:1010.4477, §4.1 (sparsity); Garey–Johnson, *Computers
and Intractability*, SP12. The binary-load family and reduction are derived here.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BalancedRealizationLP

open Finset MetaMathlibExt MetaMathlibExt.Complexity.NPComplete.Partition

private theorem positive_sum (l : List ℕ) : (l.filter (fun a => decide (0 < a))).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

private theorem sublistSum_iff_mask (l : List ℕ) (t : ℕ) :
    (∃ w : List ℕ, w.Sublist l ∧ w.sum = t) ↔
      ∃ m : Fin l.length → Bool, (∑ i, (m i).toNat * l.get i) = t := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases List.sublist_cons_iff.mp hw with h | ⟨r, rfl, hr⟩
      · obtain ⟨m, hm⟩ := (ih w.sum).mp ⟨w, h, rfl⟩
        exact ⟨Fin.cases false m, by simpa [Fin.sum_univ_succ] using hm⟩
      · obtain ⟨m, hm⟩ := (ih r.sum).mp ⟨r, hr, rfl⟩
        refine ⟨Fin.cases true m, ?_⟩
        rw [List.sum_cons, ← hm]
        simp [Fin.sum_univ_succ]
    · rintro ⟨m, rfl⟩
      obtain ⟨w, hw, he⟩ := (ih _).mpr ⟨fun i => m i.succ, rfl⟩
      cases h : m 0 with
      | true => exact ⟨a :: w, hw.cons_cons a, by simp [Fin.sum_univ_succ, he, h]⟩
      | false => exact ⟨w, hw.cons a, by simp [Fin.sum_univ_succ, he, h]⟩

private theorem partition_pos_mask (l : List ℕ) :
    let p := l.filter (fun a => decide (0 < a))
    PartitionFeasible l ↔ ∃ s : Finset (Fin p.length), 2 * (∑ i ∈ s, p.get i) = ∑ i, p.get i := by
  dsimp only
  let p := l.filter (fun a => decide (0 < a))
  change PartitionFeasible l ↔ ∃ s : Finset (Fin p.length), 2 * (∑ i ∈ s, p.get i) = ∑ i, p.get i
  have hsum : (∑ i, p.get i) = l.sum := by
    rw [← Fin.sum_ofFn, List.ofFn_get, positive_sum]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨m, hm⟩ := (sublistSum_iff_mask p w.sum).mp
      ⟨w.filter _, hw.filter _, positive_sum _⟩
    refine ⟨univ.filter (fun i => m i = true), ?_⟩
    have entry (i : Fin p.length) : (if m i = true then p.get i else 0) =
        (m i).toNat * p.get i := by cases m i <;> simp
    rw [sum_filter, hsum, ← he, Nat.mul_comm w.sum, ← hm]
    exact congrArg (2 * ·) (sum_congr rfl fun i _ => entry i)
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw, he⟩ := (sublistSum_iff_mask p (∑ i ∈ s, p.get i)).mpr
      ⟨fun i => decide (i ∈ s), by
        calc
          _ = ∑ i, (if i ∈ s then p.get i else 0) := sum_congr rfl fun i _ => by
            by_cases h : i ∈ s <;> simp [h]
          _ = _ := Fintype.sum_ite_mem s p.get⟩
    exact ⟨w, hw.trans (List.filter_sublist ..), by rw [he, Nat.mul_comm, hs, hsum]⟩

open Classical in
/-- On a binary-encoded list of natural supplier loads, omit the zeros and let `n` be the
remaining length. Accept if at most `n` reversible pairs, with nonnegative equal forward
and reverse rates, realize the specified one-species coefficients on the `n+2` complexes
of `supplyExponents n` at unit concentration. A decoding failure is rejected.

Sources: Two-receiver family derived here for Szederkényi–Hangos, §4.1. -/
noncomputable def sparseSupplyDecision : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := List ℕ) x with
  | none => false
  | some l =>
    let p := l.filter (fun a => decide (0 < a))
    decide (∃ (u v : Fin p.length → Fin p.length ⊕ Bool) (r : Fin p.length → ℝ),
      (∀ i, 0 ≤ r i) ∧ pairCoefficients (supplyExponents p.length) u v r = supplyDemand p.get)

/-- On every raw bitstring the two-receiver sparse decision agrees with binary PARTITION.
Discarding zero loads changes neither the attainable sublist sums nor the total.

Sources: Derived here from the two-receiver reduction; Garey–Johnson, SP12. -/
theorem sparseSupplyDecision_eq_partition : sparseSupplyDecision = partitionDec := by
  funext x
  unfold sparseSupplyDecision partitionDec
  cases BitstringEncoding.bitDecode (α := List ℕ) x with
  | none => rfl
  | some l =>
    let p := l.filter (fun a => decide (0 < a))
    have hp (i : Fin p.length) : 0 < p.get i := by
      exact of_decide_eq_true (List.mem_filter.mp (p.get_mem i)).2
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      ((partition_pos_mask l).trans (partition_iff_sparse_detailed p.get hp)).symm

/-- Even on the binary-load two-receiver family, existence of a detailed-balanced
realization with the specified pair budget is NP-hard under polynomial-time many-one
reductions. This is a statement about minimum reaction count, not mere feasibility or the
densest realization. The encoding is the load list, not a general-purpose matrix format.

Sources: Derived here from the reduction `partition_iff_sparse_detailed` and the binary
PARTITION theorem (Garey–Johnson, SP12); Szederkényi–Hangos, §4.1. -/
theorem sparseSupplyDecision_npHard (L : ComplexityTheory.DecisionProblem)
    (hL : L ∈ ComplexityTheory.NP) : Cslib.CookLevin.PolyManyOneRed L sparseSupplyDecision := by
  rw [sparseSupplyDecision_eq_partition]
  exact partition_npComplete.2 L hL

end Domains.Biology.Dynamics.BalancedRealizationLP
