/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cost certificates for ordered term inspection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. Vadhan assigns an input to its
first satisfied term to avoid duplicate counting. Here the order itself is optimized for weighted
inspection cost, with arbitrary overlap.
-/

@[expose] public section
namespace MathlibExt.Probability.OverlappingTermScanCertificates
open Finset
variable {I K : Type*} [DecidableEq I] [DecidableEq K]

/-- **Inputs reaching a prefix.** From a finite population retain inputs satisfying none
of the previously inspected terms. Each term is an arbitrary set of inputs; neither
independence nor disjointness is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. Vadhan singles out the first
satisfied DNF clause. Here a prefix is summarized by its set of inspected tests. -/
def live (A : Finset I) (E : K → Finset I) (S : Finset K) := A \ S.biUnion E

/-- **Weighted work of a fixed order.** Each term charges its inspection cost only on
inputs still unresolved, then removes the inputs it covers. The total is a weighted sum;
for nonnegative weights with total 1 it is the expected work, including inputs with no match.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. The source tests whether a term
is first to accept. Here differing per-term costs make the scan order matter. -/
noncomputable def work (A : Finset I) (E : K → Finset I) (p : I → ℝ) (c : K → ℝ) :
    Finset K → List K → ℝ
  | _,[] => 0
  | S,i::L => c i*(∑ x ∈ live A E S,p x) + work A E p c (insert i S) L

/-- **Local exchange after arbitrary previous tests.** For any prefix, swapping two
successive inspections changes total cost by the first cost times the second term's newly
covered weight, minus the second cost times the first term's newly covered weight. Only
coverage among the inputs reaching that prefix counts; marginal acceptance rates on the
original population may give the wrong comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. The book uses a fixed term order.
This signed exchange formula for overlapping predicates is derived here. -/
theorem adjacent (A : Finset I) (E : K → Finset I) (p : I → ℝ) (c : K → ℝ) (S : Finset K)
    (i j : K) (L : List K) :
    work A E p c S (i::j::L)-work A E p c S (j::i::L) =
      c i*(∑ x ∈ live A E S ∩ E j,p x)-c j*(∑ x ∈ live A E S ∩ E i,p x) := by
  have diff k : live A E (insert k S) = live A E S \ E k := by ext x; simp [live]; tauto
  have mass k : (∑ x ∈ live A E (insert k S),p x) + (∑ x ∈ live A E S ∩ E k,p x) =
      ∑ x ∈ live A E S,p x := by
    rw [diff]; have z := sum_sdiff (f := p) (inter_subset_left : live A E S ∩ E k ⊆ live A E S)
    simpa only [sdiff_inter_self_left] using z
  simp only [work,insert_comm j i S]; nlinarith only [congrArg (fun z : ℝ ↦ c j*z) (mass i),
    congrArg (fun z : ℝ ↦ c i*z) (mass j)]

/-- **Complete scan.** Read each remaining member of a fixed finite term set exactly once.
Completeness checks only the schedule, not whether a particular input will reach its end.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. The source chooses the first
satisfied term in a list. This relation tracks which partial schedules still need completion. -/
inductive Complete (T : Finset K) : Finset K → List K → Prop
  | done : Complete T T []
  | take {S i L} : i ∈ T → i ∉ S → Complete T (insert i S) L → Complete T S (i::L)

/-- **Tight steps certify a global minimum.** Give each inspected subset a proposed lower
bound on remaining weighted work, zero at the complete set. If it never exceeds the charge
for the next term plus the next bound, it lower-bounds every complete order. A list along
which adding up these local slacks gives zero attains the bound and is globally optimal;
for a complete scan all slacks are nonnegative. This is a verification certificate rather
than a claim that adjacent-order optimality suffices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33 and Theorem 2.34, pp. 29–30. Vadhan counts through a
first-owner convention. This subset-potential proof of optimal fixed scan order is derived here.
-/
theorem certify (A : Finset I) (E : K → Finset I) (p : I → ℝ) (c : K → ℝ) (T : Finset K)
    (V : Finset K → ℝ) (endV : V T = 0)
    (low : ∀ S i, i ∈ T → i ∉ S → V S ≤ c i * (∑ x ∈ live A E S, p x) + V (insert i S)) :
    let tight : Finset K → List K → Prop := fun S L ↦ ∀ (pre : List K) i post,
      L=pre++i::post → let U := S ∪ pre.toFinset
      V U=c i*(∑ x ∈ live A E U,p x)+V (insert i U)
    ∀ S L, Complete T S L → V S ≤ work A E p c S L ∧
      (tight S L → work A E p c S L = V S) ∧
      (work A E p c S L = V S → ∀ L', Complete T S L' → work A E p c S L ≤ work A E p c S L') := by
  intro tight
  have bound {S L} (h : Complete T S L) : V S ≤ work A E p c S L := by
    induction h with
    | done => simp [work,endV]
    | take hi hn _ ih => exact (low _ _ hi hn).trans (add_le_add_right ih _)
  intro S L h; refine ⟨bound h,?_,fun eq _ other ↦ eq ▸ bound other⟩
  induction h with
  | done => simp [work,endV]
  | @take S i L hi hn full ih =>
    intro hit
    have one := hit [] i L rfl; simp only [List.toFinset_nil,union_empty] at one
    have tail : tight (insert i S) L := by
      intro pre j post eq; have v := hit (i::pre) j post (by simp [eq])
      simpa only [List.toFinset_cons,union_insert,insert_union] using v
    rw [work,ih tail,← one]

end MathlibExt.Probability.OverlappingTermScanCertificates
