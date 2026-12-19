/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Ordering seed blocks by lookup cost

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. Vadhan bounds intersections and
uses lookup tables for restricted predicates. The ordering criterion for their total table lengths
is proved here, not a PRG circuit-size result.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OrderedDesignLookupBudget
open Finset
variable {I U : Type*} [DecidableEq I]

/-- **Full restricted table length.** For two finite blocks of binary seed sites, exterior
fixing leaves only their common sites variable in the earlier query. Count one entry for each
possible assignment to those common sites. This charges an uncompressed table, even if the
predicate happens to ignore some of its inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. Vadhan uses bounded overlaps to
realize earlier bits by lookup tables. This cost counts entries rather than circuit gates. -/
def entries [DecidableEq U] (blocks : I → Finset U) (i j : I) : ℕ := 2 ^ (blocks i ∩ blocks j).card

/-- **Load seen by the last block.** For a finite family of candidate blocks sum the supplied
nonnegative integral lookup costs against the other blocks. Costs may be asymmetric. The
self-cost is never counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The proof of Theorem 7.24 budgets
previous queries. This set-indexed sum is local and allows general costs. -/
def load (w : I → I → ℕ) (i : I) (S : Finset I) := ∑ j ∈ S.erase i, w i j

/-- **Reverse construction of an order.** Read the list from last block to first. Every head
must be new, must fit its own budget against the tail, and leave an admissible tail. This
representation avoids any cost for a block before it has been added to the forward order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The source fixes an output order.
This admissibility criterion for choosing an order is defined here. -/
def Fits (w : I → I → ℕ) (cap : I → ℕ) : List I → Prop
  | [] => True
  | i::L => i ∉ L ∧ (∑ j ∈ L.toFinset, w i j) ≤ cap i ∧ Fits w cap L

/-- **An exact obstruction to a lookup order.** Given any finite indexed family and an
individual budget for each block, an order respecting every budget exists exactly when each
nonempty subfamily has a block whose load against all others in that subfamily fits. The
criterion applies directly to full overlap tables, not just a uniform intersection bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The source bounds table sizes in
a specified order. The obstruction criterion and reverse greedy proof are derived here. -/
theorem criterion (w : I → I → ℕ) (cap : I → ℕ) (S : Finset I) :
    (∃ L : List I, L.toFinset = S ∧ Fits w cap L) ↔
      ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, load w i T ≤ cap i := by
  constructor
  · rintro ⟨L,rfl,hL⟩ T sub hn; induction L with
    | nil => simp_all
    | cons i L ih =>
      obtain ⟨ni,ok,tail⟩ := hL; by_cases hi : i ∈ T
      · refine ⟨i,hi,?_⟩
        have q : T.erase i ⊆ L.toFinset := by
          intro x hx; have mem := sub (mem_of_mem_erase hx)
          simpa [List.toFinset_cons,ne_of_mem_erase hx] using mem
        exact (sum_le_sum_of_subset_of_nonneg q (by simp)).trans ok
      · apply ih tail; intro x hx; have m := sub hx
        simpa [List.toFinset_cons,show x ≠ i from fun e ↦ hi (e ▸ hx)] using m
  · intro good; induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hn : S.Nonempty
      · obtain ⟨i,hi,h⟩ := good S Subset.rfl hn
        obtain ⟨L,eq,fit⟩ := ih (S.erase i) (erase_ssubset hi)
          fun T ht ↦ good T (ht.trans (erase_subset ..))
        refine ⟨i::L,by simp [eq,hi],?_,?_,fit⟩
        · intro m; have e : i ∈ L.toFinset := List.mem_toFinset.mpr m; simp [eq] at e
        · simpa only [eq,load] using h
      · exact ⟨[],by simp [not_nonempty_iff_eq_empty.mp hn],trivial⟩

/-- **Optimal uniform advice budget.** Take the maximum, over all nonempty subfamilies, of
that subfamily's smallest possible removal load. A uniform budget works for the finite design
exactly when it reaches this integer. For the empty family the maximum is defined to be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The source gives a bound from a
uniform overlap cap. The optimal per-order full-table budget is proved here. -/
theorem optimum (w : I → I → ℕ) (S : Finset I) (b : ℕ) :
    let best := S.powerset.sup fun T ↦ if h : T.Nonempty then T.inf' h (fun i ↦ load w i T) else 0
    (∃ L : List I, L.toFinset = S ∧ Fits w (fun _ ↦ b) L) ↔ best ≤ b := by
  intro best; rw [criterion]; dsimp [best]; rw [Finset.sup_le_iff]; constructor
  · intro h T ht; split_ifs with n
    · obtain ⟨i,hi,g⟩ := h T (mem_powerset.mp ht) n; exact (inf'_le _ hi).trans g
    · exact Nat.zero_le _
  · intro h T sub n; have e := h T (mem_powerset.mpr sub); simp only [dite_eq_left n] at e
    obtain ⟨i,hi,eq⟩ := exists_mem_eq_inf' n (fun i ↦ load w i T)
    exact ⟨i,hi,eq ▸ e⟩

end MathlibExt.Combinatorics.OrderedDesignLookupBudget
