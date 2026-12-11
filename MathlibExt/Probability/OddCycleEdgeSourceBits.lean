/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Strong extraction on odd-cycle edge sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines
extraction and its public-seed variant. The sharp finite guarantee for this particular source
family and a realizing coloring are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OddCycleEdgeSourceBits
open Finset
variable {n : ℕ}

/-- **Successor on a cycle of odd length.** The last vertex wraps to zero. Taking $n≥1$
gives an ordinary cycle of length $2n+1$; $n=0$ gives a single loop.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan allows a
specified class of sources. The endpoint pair indexed by each cycle vertex is used here. -/
def next (i : Fin (2 * n + 1)) : Fin (2 * n + 1) := if h : i.val+1 < 2*n+1 then ⟨i.val+1,h⟩ else 0

/-- **Output bias defect on one edge.** For each public seed, color the cycle vertices by
a bit. On the uniform source on an edge, the conditional error from a fair bit is one half
for a monochrome edge and zero otherwise. This function counts the bad seeds without the
factor of two or the seed-count normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Definition 6.16
discloses the seed and compares the joint law to uniform. The monochrome count for an edge source
is local. -/
def failures {S : Type*} [Fintype S] (f : S → Fin (2 * n + 1) → Bool) (i : Fin (2 * n + 1)) :=
  #{s | f s i=f s (next i)}

private theorem one (f : Fin (2 * n + 1) → Bool) : ∃ i, f i=f (next i) := by
  by_contra! no
  have parity (i : Fin (2 * n + 1)) : f i=if i.val%2=0 then f 0 else !(f 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have nx : next i.castSucc=i.succ := by unfold next; rw [dite_eq_left (by simp)]; rfl
      have ne := no i.castSucc; rw [nx,ih] at ne
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      change f i.succ = if (i.val+1)%2=0 then f 0 else !(f 0)
      by_cases e : i.val%2=0
      · have v : (i.val+1)%2 ≠ 0 := by omega
        simp only [e,ite_true] at ne; simp only [v,ite_false]
        cases h0 : f 0 <;> cases hs : f i.succ <;> simp_all
      · have v : (i.val+1)%2=0 := by omega
        simp only [e,ite_false] at ne; simp only [v,ite_true]
        cases h0 : f 0 <;> cases hs : f i.succ <;> simp_all
  let last := Fin.last (2*n)
  have ret : next last=0 := by simp [last,next]
  have eq := parity last; have z : last.val%2=0 := by simp [last]
  exact no last (by rw [ret]; simpa [z] using eq)

/-- **A public seed with one defect at a prescribed edge.** Alternate the coloring from
vertex zero, toggling the parity convention once immediately after the selected edge.
Every other edge, including the wrap edge when it was not selected, then has opposite bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. The source does not
prescribe how to label the endpoints of a cycle. This explicit family attains the finite
edge-source bound below. -/
def color (s i : Fin (2 * n + 1)) := xor (decide (i.val%2=1)) (decide (s.val < i.val))

/-- **Sharp public-seed guarantee for odd-cycle sources.** For any finite nonempty seed
set and any bit output rule, at least one edge has a monochrome fraction of at least
$1/(2n+1)$. For an empty seed set the unnormalized inequality reads zero against zero.
Under the explicit uniform family indexed by the cycle vertices, every edge
has exactly one bad seed. Thus the optimal worst-edge public-seed statistical distance is
$1/(2(2n+1))$. The conclusion concerns uniform endpoint sources, not arbitrary sources
of the same min-entropy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan defines the
strong extractor error. This sharp odd-cycle optimization and matching construction are derived
here. -/
theorem sharp {S : Type*} [Fintype S] (f : S → Fin (2 * n + 1) → Bool) :
    (∃ i, Fintype.card S ≤ (2*n+1)*failures f i) ∧ ∀ i : Fin (2 * n + 1), failures color i=1 := by
  classical
  have each s : 1 ≤ #{i | f s i=f s (next i)} := card_pos.mpr (by
    obtain ⟨i,h⟩ := one (f s); exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have total : Fintype.card S ≤ ∑ i,failures f i := calc
    Fintype.card S = ∑ _ : S,(1:ℕ) := by simp
    _ ≤ ∑ s : S, #{i | f s i=f s (next i)} := sum_le_sum fun s _ ↦ each s
    _ = ∑ i,failures f i := by simp only [failures,card_filter]; rw [sum_comm]
  obtain ⟨j,_,mx⟩ := univ.exists_max_image (failures f) univ_nonempty
  refine ⟨⟨j,total.trans ?_⟩,?_⟩
  · calc
      _ ≤ ∑ _ : Fin (2 * n + 1), failures f j := sum_le_sum fun i hi ↦ mx i hi
      _ = _ := by simp
  intro i; have eq : univ.filter (fun s ↦ color s i=color s (next i)) = {i} := by
    ext s; simp only [mem_filter,mem_univ,true_and,mem_singleton]; unfold color next
    split_ifs with h
    · simp only; by_cases a : i.val%2=1 <;> by_cases b : (i.val+1)%2=1 <;>
        by_cases c : s.val < i.val <;> by_cases d : s.val < i.val+1 <;>
        simp [a,b,c,d,Fin.ext_iff] <;> omega
    · have e : i.val=2*n := by omega
      have even : i.val%2=0 := by omega
      simp [even,Fin.ext_iff]; omega
  simp [failures,eq]

end MathlibExt.Probability.OddCycleEdgeSourceBits
