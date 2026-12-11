/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # First-moment clique bounds by uniform labeled-graph enumeration -/

@[expose] public section
namespace CliqueMoment

/-- **All graphs in the fair-edge model on a specified vertex set.**
Represent an undirected loopless edge by its unordered two-element set of endpoints. A graph
is a subset of the eligible edges. Equiprobable graph masks model independent fair edge bits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 introduction, p. 269 and Chapter 15 exercises, Exercise 2 with hint, p. 279,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the chapter's uniform
random labeled graph model. -/
def graphs {V : Type*} (s : Finset V) := (s.powersetCard 2).powerset

private theorem upper {A : Type*} [DecidableEq A] (S T : Finset A) (sub : T ⊆ S) :
    (S.powerset.filter (T ⊆ ·)).card = 2^(S.card-T.card) := by
  have eq : (S.powerset.filter (T ⊆ ·)).card = (S\T).powerset.card := by
    apply Finset.card_bij' (fun U _ => U\T) (fun U _ => U∪T)
    all_goals intro U h
    all_goals simp only [Finset.mem_filter,Finset.mem_powerset] at h ⊢
    all_goals grind
  rw [eq,Finset.card_powerset,Finset.card_sdiff_of_subset sub]

/-- **The exact number of graph-clique incidences bounds the number of graphs with a clique.**
For $n$ labeled vertices, every fixed $k$-set requires exactly
$\binom k2$ edges. The other $\binom n2-\binom k2$ edges vary freely. Summing over all
$k$-sets counts a graph once per clique, so this incidence total bounds how many
graphs contain at least one $k$-clique. Divide by $2^{\binom n2}$ to obtain the first
moment and the union bound, not a general running-time estimate for clique search.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 introduction, p. 269 and Chapter 15 exercises, Exercise 2 with hint, p. 279,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise hints at a clique
probability estimate. This proves its exact finite incidence count under the introductory
fair-edge model. -/
theorem incidence {V : Type*} [DecidableEq V] (s : Finset V) (k : Nat) :
    let cl := s.powersetCard k
    let B := s.card.choose k * 2^(s.card.choose 2-k.choose 2)
    (∀ C ∈ cl, ((graphs s).filter fun E => C.powersetCard 2 ⊆ E).card =
      2^(s.card.choose 2-k.choose 2)) ∧
    (∑ E ∈ graphs s, (cl.filter (fun C => C.powersetCard 2 ⊆ E)).card) = B ∧
    ((graphs s).filter fun E => ∃ C ∈ cl, C.powersetCard 2 ⊆ E).card ≤ B := by
  intro cl B
  have fiber (C : Finset V) (h : C ∈ cl) : ((graphs s).filter fun E => C.powersetCard 2 ⊆ E).card =
      2^(s.card.choose 2-k.choose 2) := by
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp h
    have inc : C.powersetCard 2 ⊆ s.powersetCard 2 := fun x hx =>
      Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_powersetCard.mp hx).1.trans sub,(Finset.mem_powersetCard.mp hx).2⟩
    simpa [graphs,Finset.card_powersetCard,sz] using upper (s.powersetCard 2) (C.powersetCard 2) inc
  have double : (∑ E ∈ graphs s, (cl.filter (fun C => C.powersetCard 2 ⊆ E)).card) = B := by
    calc _ = ∑ C ∈ cl, ((graphs s).filter fun E => C.powersetCard 2 ⊆ E).card := by
                simp only [Finset.card_filter]; rw [Finset.sum_comm]
         _ = _ := by rw [Finset.sum_const_nat fiber]; simp [cl,B,Finset.card_powersetCard]
  refine ⟨fiber,double,?_⟩; rw [←double,Finset.card_filter]; apply Finset.sum_le_sum
  intro E _; split
  next h => obtain ⟨C,hC,e⟩ := h; exact Finset.card_pos.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,e⟩⟩
  next => exact Nat.zero_le _

end CliqueMoment
