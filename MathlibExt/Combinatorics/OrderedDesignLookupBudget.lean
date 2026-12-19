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

/-- **Load seen by the last block.** For natural-number costs $w$, a block $i$ and a finite
subfamily $S$, the load is $\sum_{j\in S,\,j\ne i} w(i,j)$: block $i$ pays the row $w(i,\cdot)$
over all other members of $S$. Costs may be asymmetric. The self-cost is never counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The proof of Theorem 7.24 budgets
previous queries. This set-indexed sum is local and allows general costs. -/
def load (w : I → I → ℕ) (i : I) (S : Finset I) := ∑ j ∈ S.erase i, w i j

/-- **Reverse construction of an order.** Read the list from last block to first. The empty
list fits. A list with head $i$ and tail $L$ fits when $i$ does not occur in $L$, the current
block $i$ pays $\sum_{j} w(i,j)$ over the distinct earlier blocks $j$ of $L$ and this is at most
its budget $\mathrm{cap}(i)$, and $L$ itself fits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The source fixes an output order.
This admissibility criterion for choosing an order is defined here. -/
def Fits (w : I → I → ℕ) (cap : I → ℕ) : List I → Prop
  | [] => True
  | i::L => i ∉ L ∧ (∑ j ∈ L.toFinset, w i j) ≤ cap i ∧ Fits w cap L

/-- **An exact obstruction to a lookup order.** Let $w$ be arbitrary natural-number costs,
where block $i$ pays $w(i,j)$ for each earlier block $j$, and let $\mathrm{cap}(i)$ be an
individual budget for each block. For a finite set $S$ of blocks, some list whose elements are
exactly $S$ fits (each block's cost against the earlier ones is within its budget) exactly when
every nonempty subfamily $T\subseteq S$ has a block $i\in T$ with $\sum_{j\in T,\,j\ne i} w(i,j)
\le \mathrm{cap}(i)$.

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

/-- **Optimal uniform advice budget.** For natural-number costs $w$ (block $i$ pays $w(i,j)$ for
each earlier block $j$) and a finite set $S$ of blocks, let $\beta$ be the maximum, over all
nonempty subfamilies $T\subseteq S$, of $\min_{i\in T}\sum_{j\in T,\,j\ne i} w(i,j)$, and zero
when $S$ is empty. Then some order of $S$ meets the uniform budget $b$ for every block exactly
when $b\ge\beta$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.2, Definition 7.21 and proof of Theorem 7.24, pp. 233–235. The source gives a bound from a
uniform overlap cap. The optimal uniform budget over all orders is proved here. -/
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
