/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **A single message book for parallel set selection.**
Alice has $k$ subsets of size $t$ of an $n$-element universe, and Bob has no private input.
They must agree on one element from each set. If
$\binom nt^k(n^k-t^k)^m<(n^k)^m$, a fixed list of $m$ answer tuples works for every input:
Alice need only send the index of a tuple in the list. The subtraction in the criterion is
$\max\{n^k-t^k,0\}$; no positive size assumptions are required.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Exercise 1.10, p. 31.
The finite counting criterion is the probabilistic construction for the parallel case. -/
theorem product_selection_messages (n t k m : ℕ)
    (h : n.choose t ^ k * (n ^ k - t ^ k) ^ m < (n ^ k) ^ m) :
    ∃ book : Fin m → Fin k → Fin n, ∀ A : Fin k → Finset (Fin n),
      (∀ i, (A i).card = t) → ∃ j, ∀ i, book j i ∈ A i := by
  classical
  let T := Fin k → Fin n
  let Books := Fin m → T
  let inputs := Fintype.piFinset (fun _ : Fin k => univ.powersetCard t :
    Fin k → Finset (Finset (Fin n)))
  let misses (A : Fin k → Finset (Fin n)) := Fintype.piFinset
    (fun _ : Fin m => (Fintype.piFinset A)ᶜ)
  have ct (A) (ha : A ∈ inputs) : (misses A).card = (n^k-t^k)^m := by
    have sizes (i) : (A i).card = t := (mem_powersetCard.mp (Fintype.mem_piFinset.mp ha i)).2
    simp [misses,card_compl,sizes]
  have inp : inputs.card = n.choose t ^ k := by simp [inputs,card_powersetCard]
  have bound := card_biUnion_le (s := inputs) (t := misses)
  have less : (inputs.biUnion misses).card < Fintype.card Books := by
    calc (inputs.biUnion misses).card ≤ ∑ A ∈ inputs, (misses A).card := bound
         _ = n.choose t ^ k * (n^k-t^k)^m := by rw [sum_congr rfl ct,sum_const,inp]; rfl
         _ < _ := by simpa [Books,T,Fintype.card_fun] using h
  obtain ⟨book,_,outside⟩ := exists_mem_notMem_of_card_lt_card (less.trans_eq card_univ.symm)
  refine ⟨book,fun A size => ?_⟩; by_contra! absent
  apply outside; apply mem_biUnion.mpr; refine ⟨A,?_,?_⟩
  · exact Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨subset_univ _,size i⟩
  · apply Fintype.mem_piFinset.mpr; intro j; apply mem_compl.mpr; intro all
    obtain ⟨i,hi⟩ := absent j; exact hi (Fintype.mem_piFinset.mp all i)

end MathlibExt.Computability.CommunicationComplexity
