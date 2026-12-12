/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Acceptance tables for a fixed budget of biased tosses -/

@[expose] public section
namespace CoinLayers
open Finset

/-- **The layer count is the number of accepted outcomes having exactly the specified heads count.**
An outcome is the subset of toss positions that came up heads. A deterministic table is
the finite family of outcomes on which it accepts; no symmetry of the table is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemmas 7.14–7.15, pp. 124–125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book discusses biased-coin
simulations. Proved here. -/
def layer {n : Nat} (T : Finset (Finset (Fin n))) (k : Nat) := (T.filter (fun s => s.card=k)).card

/-- **Every integral layer profile within the binomial capacities can occur.**
For a fixed number of tosses the counts at different heads counts have no further joint
restriction. Under independent tosses of rational bias $p$ in $[0,1]$, the acceptance
mass is the sum of these counts times the mass of one outcome from the corresponding
layer. The same identity between expressions holds for any rational argument. This is
for a fixed toss budget, not for unbounded random stopping rules.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.3, Lemmas 7.14–7.15, pp. 124–125,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book discusses biased-coin
simulations. Proved here. -/
theorem realize (n : Nat) (c : Fin (n + 1) → Nat) :
    ((∃ T : Finset (Finset (Fin n)), ∀ k : Fin (n+1), layer T k=c k) ↔
      ∀ k, c k≤n.choose k) ∧ ∀ (T : Finset (Finset (Fin n))) (p : ℚ),
      (∑ s ∈ T, p^s.card*(1-p)^(n-s.card))=
        ∑ k : Fin (n+1), (layer T k:ℚ)*p^k.val*(1-p)^(n-k.val) := by
  classical
  let size (s : Finset (Fin n)) : Fin (n+1) := ⟨s.card,by have := s.card_le_univ; simp_all⟩
  let L (k : Fin (n+1)) := (univ : Finset (Fin n)).powersetCard k.val
  have inL (s : Finset (Fin n)) (k : Fin (n+1)) : s ∈ L k ↔ s.card=k := by simp [L]
  have sz (k : Fin (n+1)) : (L k).card=n.choose k := by simp [L]
  constructor
  · constructor
    · rintro ⟨T,h⟩ k; rw [←h,←sz]; apply card_le_card; intro s m
      exact (inL ..).2 (mem_filter.mp m).2
    · intro h
      choose F sub card using fun k =>
        exists_subset_card_eq (show c k≤(L k).card by simpa [sz] using h k)
      refine ⟨univ.biUnion F,?_⟩; intro k; unfold layer; rw [←card k]; congr 1; ext s
      simp only [mem_filter,mem_biUnion,mem_univ,true_and]; constructor
      · rintro ⟨⟨j,mem⟩,eq⟩; have haveSize := (inL s j).1 (sub j mem)
        have same : j=k := Fin.ext (haveSize.symm.trans eq); simpa [same] using mem
      · intro mem; exact ⟨⟨k,mem⟩,(inL ..).1 (sub k mem)⟩
  · intro T p
    calc
      _=∑ k : Fin (n+1), ∑ s ∈ T.filter (fun s => size s=k), p^s.card*(1-p)^(n-s.card) := by
        symm; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
      _=_ := by
        apply sum_congr rfl; intro k _
        have eq : T.filter (fun s => size s=k)=T.filter (fun s => s.card=k.val) := by
          ext s; simp [size,Fin.ext_iff]
        rw [eq]; unfold layer
        calc
          _=∑ _s ∈ T.filter (fun s => s.card=k.val), p^k.val*(1-p)^(n-k.val) := by
            apply sum_congr rfl; intro s m; rw [(mem_filter.mp m).2]
          _=_ := by simp [mul_assoc]

end CoinLayers
