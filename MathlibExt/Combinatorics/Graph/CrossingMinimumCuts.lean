/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Corners of crossing minimum cuts

We use symmetric nonnegative capacities, with zero for an absent edge. Cut capacity then counts
an undirected edge once. Splitting the two minimum cuts and the four corner cuts into the six
pairwise weights gives the uncrossing inequalities and the half-weight identities.
-/

public section

namespace MathlibExt.Combinatorics.Graph

open Finset MaxFlowMinCutWanted

variable {V : Type*} {w : V → V → ℝ}

private abbrev between (w : V → V → ℝ) (X Y : Finset V) := ∑ x ∈ X, ∑ y ∈ Y, w x y

private theorem between_comm (hw : ∀ x y, w x y = w y x) (X Y : Finset V) :
    between w X Y = between w Y X := by
  unfold between
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ hw x y

variable [DecidableEq V]

private theorem between_union_right (X Y Z : Finset V) (h : Disjoint Y Z) :
    between w X (Y ∪ Z) = between w X Y + between w X Z := by
  unfold between
  simp_rw [sum_union h, sum_add_distrib]

/-- **Corners of two crossing minimum cuts.** Let $S,T$ be crossing minimum-cut sides of a finite
undirected network with minimum cut capacity $\lambda>0$. With $A=S\cap T$, $B=S\setminus T$,
$C=T\setminus S$, and $D=V\setminus(S\cup T)$, all four corners have cut capacity $\lambda$.
A positive weight joins two distinct vertices; zero means no edge. The assumption $\lambda>0$
records the connected-network setting. No edge joins $A$ to $D$ or $B$ to $C$. For each of the
pairs $(A,B),(B,D),(D,C),(C,A)$, the total weight of the joining edges is $\lambda/2$.

Source: H. Nagamochi and T. Kameda, “Constructing Cactus Representation for All Minimum Cuts in
an Undirected Network,” [Lemmas 3.1–3.2, pp. 139–140](https://doi.org/10.15807/jorsj.39.135),
1996. -/
theorem crossing_minimum_cut_corners [Fintype V] (w : V → V → ℝ) (hsym : ∀ x y, w x y = w y x)
    (hn : ∀ x y, 0 ≤ w x y) {L : ℝ} (_hL : 0 < L)
    (hmin : ∀ U : Finset V, U.Nonempty → Uᶜ.Nonempty → L ≤ cutCapacity w U)
    (S T : Finset V) (hS : cutCapacity w S = L) (hT : cutCapacity w T = L)
    (hA : (S ∩ T).Nonempty) (hB : (S \ T).Nonempty) (hC : (T \ S).Nonempty)
    (hD : (S ∪ T)ᶜ.Nonempty) :
    let A := S ∩ T; let B := S \ T; let C := T \ S; let D := (S ∪ T)ᶜ
    let W (X Y : Finset V) := ∑ x ∈ X, ∑ y ∈ Y, w x y
    cutCapacity w A = L ∧ cutCapacity w B = L ∧ cutCapacity w C = L ∧ cutCapacity w D = L ∧
    W A D = 0 ∧ W B C = 0 ∧ W A B = L / 2 ∧ W B D = L / 2 ∧ W D C = L / 2 ∧ W C A = L / 2 := by
  let A := S ∩ T
  let B := S \ T
  let C := T \ S
  let D := (S ∪ T)ᶜ
  change cutCapacity w A = L ∧ cutCapacity w B = L ∧ cutCapacity w C = L ∧ cutCapacity w D = L ∧
    between w A D = 0 ∧ between w B C = 0 ∧ between w A B = L / 2 ∧ between w B D = L / 2 ∧
    between w D C = L / 2 ∧ between w C A = L / 2
  have partition : S = A ∪ B ∧ T = A ∪ C ∧ Sᶜ = C ∪ D ∧ Tᶜ = B ∪ D ∧
      Aᶜ = B ∪ C ∪ D ∧ Bᶜ = A ∪ C ∪ D ∧ Cᶜ = A ∪ B ∪ D ∧ Dᶜ = A ∪ B ∪ C := by
    repeat' apply And.intro
    all_goals ext x; by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [A, B, C, D, hs, ht]
  obtain ⟨pS, pT, qS, qT, qA, qB, qC, qD⟩ := partition
  have disj : Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
    repeat' apply And.intro
    all_goals rw [disjoint_left]; intro x; simp [A, B, C, D]; tauto
  obtain ⟨dAB, dAC, dAD, dBC, dBD, dCD⟩ := disj
  have cut (X : Finset V) : cutCapacity w X = between w X Xᶜ := rfl
  have splitS := hS
  rw [cut, qS, pS] at splitS
  simp only [between, sum_union dAB, sum_union dCD, sum_add_distrib] at splitS
  have splitT := hT
  rw [cut, qT, pT] at splitT
  simp only [between, sum_union dAC, sum_union dBD, sum_add_distrib] at splitT
  have lowerA := hmin A hA (qA ▸ hB.inl.inl)
  have lowerB := hmin B hB (qB ▸ hA.inl.inl)
  have lowerC := hmin C hC (qC ▸ hA.inl.inl)
  have lowerD := hmin D hD (qD ▸ hA.inl.inl)
  have nonneg (X Y : Finset V) : 0 ≤ between w X Y :=
    sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ hn x y
  have ad := nonneg A D
  have bc := nonneg B C
  have eA := cut A
  have eB := cut B
  have eC := cut C
  have eD := cut D
  rw [qA, between_union_right _ _ _ (Finset.disjoint_union_left.mpr ⟨dBD, dCD⟩),
    between_union_right _ _ _ dBC] at eA
  rw [qB, between_union_right _ _ _ (Finset.disjoint_union_left.mpr ⟨dAD, dCD⟩),
    between_union_right _ _ _ dAC] at eB
  rw [qC, between_union_right _ _ _ (Finset.disjoint_union_left.mpr ⟨dAD, dBD⟩),
    between_union_right _ _ _ dAB] at eC
  rw [qD, between_union_right _ _ _ (Finset.disjoint_union_left.mpr ⟨dAC, dBC⟩),
    between_union_right _ _ _ dAB] at eD
  simp only [between_comm hsym B A, between_comm hsym C A, between_comm hsym C B,
    between_comm hsym D A, between_comm hsym D B, between_comm hsym D C] at splitT eB eC eD ⊢
  have zeroAD : between w A D = 0 := by linarith only [splitS, splitT, eB, eC, lowerB, lowerC, ad]
  have zeroBC : between w B C = 0 := by linarith only [splitS, splitT, eA, eD, lowerA, lowerD, bc]
  refine ⟨?_, ?_, ?_, ?_, zeroAD, zeroBC, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [splitS, splitT, eA, eB, eC, eD, lowerA, lowerB, lowerC, lowerD, zeroAD, zeroBC]

end MathlibExt.Combinatorics.Graph
