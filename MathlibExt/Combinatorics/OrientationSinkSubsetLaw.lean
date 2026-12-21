/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Joint sink events under independent edge orientations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32, is related background only: Vadhan
averages the crossing count of a random vertex cut. This experiment randomizes edge orientations
rather than vertex colors, and uses prescribed sink constraints. The orientation count and the
binomial-moment identity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OrientationSinkSubsetLaw
open Finset
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

/-- **Vertices with no outgoing oriented edge.** A Boolean per edge says which endpoint
is its tail. Parallel edges have separate labels and independent choices. Isolated vertices
always count as sinks. A loop always contributes an outgoing edge at its vertex.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32, is related background only: Vadhan studies
random cuts of graphs. This experiment makes a binary choice per edge, not per vertex. Defined
here. -/
def sinks (a b : E → V) (o : E → Bool) := univ.filter (fun v : V ↦
  ∀ e,(if o e then a e else b e) ≠ v)

/-- **Probability numerators of all joint sink events.** On a finite multigraph,
if any edge lies inside the requested sink set there is no feasible orientation. Otherwise
each edge touching that set is forced and every edge entirely outside is free. Summing the
result over size-$k$ sets gives the total $k$-th binomial moment of the sink count. Divide
both sides by the number of orientations for fair independent edge directions. Parallel
edges and degree-zero vertices need no modification.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32, is related background only: the book
averages edge contributions under independent colors. The count of orientations with a given
sink set and the binomial-moment identity are derived here. The joint constraints here are vertex
sink events under independent edge orientations; they need not be independent themselves. -/
theorem joint [DecidableEq E] (a b : E → V) :
    let ways := fun S : Finset V ↦ if ∃ e,a e ∈ S ∧ b e ∈ S then 0 else
      2^(#{e : E | a e ∉ S ∧ b e ∉ S})
    (∀ S,#{o : E → Bool | S ⊆ sinks a b o}=ways S) ∧
      ∀ k,(∑ o : E → Bool,(sinks a b o).card.choose k)=
        ∑ S ∈ (univ : Finset V).powersetCard k,ways S := by
  classical
  intro ways
  have all (S : Finset V) : #{o : E → Bool | S ⊆ sinks a b o}=ways S := by
    let f := fun (e : E) (h : Bool) ↦ if (if h then a e else b e) ∈ S then (0:ℕ) else 1
    have prod (o : E → Bool) : (if S ⊆ sinks a b o then 1 else 0)=∏ e,f e (o e) := by
      by_cases s : S ⊆ sinks a b o
      · rw [ite_eq_left s]; symm; apply prod_eq_one; intro e _; apply ite_eq_right; intro m
        exact (mem_filter.mp (s m)).2 e rfl
      · rw [ite_eq_right s]; symm; by_contra nz; apply s; intro v hv; apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩; intro e eq; apply nz; apply prod_eq_zero (mem_univ e)
        simp [f,eq,hv]
    rw [card_filter]; simp_rw [prod]; rw [← Fintype.prod_sum f]
    dsimp only [ways]; split_ifs with blocked
    · obtain ⟨e,l,r⟩ := blocked; exact prod_eq_zero (mem_univ e) (by simp [f,l,r])
    · have row e : (∑ h,f e h)=if a e ∉ S ∧ b e ∉ S then 2 else 1 := by
        have ne := not_exists.mp blocked e
        by_cases l : a e ∈ S <;> by_cases r : b e ∈ S <;> simp_all [f]
      simp_rw [row]; rw [← prod_filter]; simp
  refine ⟨all,?_⟩; intro k
  have ct o : (sinks a b o).card.choose k=∑ S ∈ (univ : Finset V).powersetCard k,
      if S ⊆ sinks a b o then 1 else 0 := by
    rw [← card_powersetCard,← card_filter]; congr 1; ext S; simp [mem_powersetCard,and_comm]
  simp_rw [ct]; rw [sum_comm]; apply sum_congr rfl; intro S _; rw [← card_filter,all]

end MathlibExt.Combinatorics.OrientationSinkSubsetLaw
