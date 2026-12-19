/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchedBipartiteInverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Digraph Digraph.MatchedPairs SimpleGraph Matrix Finset

private def forward (n : ℕ) : Digraph (Fin n) := ⟨(· < ·)⟩
private instance (n : ℕ) : DecidableRel (forward n).Adj :=
  fun i j => inferInstanceAs (Decidable (i < j))
private lemma forward_acyclic (n : ℕ) : (forward n).IsAcyclic := by
  let o : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  exact Digraph.IsTopologicalOrder.isAcyclic (σ := o) (fun _ _ h => h)

private lemma entry {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (ac : D.IsAcyclic) (i j : V) : (biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ i j =
      walkSum D (fun _ _ => (-1 : ℤ)) i j := by
  rw [walkSum_eq_pathMatrix D ac]
  simpa using congrArg (fun M : Matrix V V ℤ => M i j)
    (biadjacency_inverse D ac (fun _ => (1 : ℤˣ)) (fun _ _ => 1))

-- Direct 0→2 and indirect 0→1→2 cancel, although 2 is reachable.
example : let D := forward 3
    (∃! M : (graph D).Subgraph, M.IsPerfectMatching) ∧ D.Adj 0 2 ∧
    (biadjacency D (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ 0 2 = 0 := by
  intro D
  refine ⟨(unique_perfect_iff D (forward_acyclic 3).irrefl).mpr (forward_acyclic 3), by decide, ?_⟩
  rw [entry D (forward_acyclic 3)]; decide +kernel

-- The diamond has two even routes and no odd route from 0 to 3.
private def diamond : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 3)
private instance : DecidableRel diamond.Adj := fun _ _ => by unfold diamond; infer_instance
private lemma diamond_acyclic : diamond.IsAcyclic :=
  Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 4).symm)
    (by decide +kernel : ∀ ⦃i j : Fin 4⦄, diamond.Adj i j → i < j)
example : (biadjacency diamond (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ 0 3 = 2 := by
  rw [entry diamond diamond_acyclic]; decide +kernel

-- Weighted triangular matrix, with matching weights 2, 3, 5; the two paths from
-- 0 to 2 contribute -7/(2*5) and (6*2)/(2*3*5).
example : let d : Fin 3 → ℚ := ![2, 3, 5]
    let w : Fin 3 → Fin 3 → ℚ := fun i j => if i = 0 then (if j = 1 then 6 else 7) else 2
    (biadjacency (forward 3) d w).det = 30 ∧ (biadjacency (forward 3) d w)⁻¹ 0 2 = -3/10 := by
  intro d w
  let u (i : Fin 3) : ℚˣ := Units.mk0 (d i) ((by decide : ∀ i : Fin 3, d i ≠ 0) i)
  constructor
  · rw [det_biadjacency _ (forward_acyclic 3)]; decide +kernel
  · have eq := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2)
      (biadjacency_inverse _ (forward_acyclic 3) u w)
    change (biadjacency _ d w)⁻¹ 0 2 = _ at eq
    rw [eq]; change pathMatrix (forward 3) _ 0 2 * (↑(u 2)⁻¹ : ℚ) = _
    rw [← walkSum_eq_pathMatrix _ (forward_acyclic 3)]; decide +kernel

-- An oriented pentagon with acyclic orientation. Each edge is the only path between its
-- endpoints. Signing every inverse entry nonnegative would require two-coloring an odd cycle.
private def pent : Digraph (Fin 5) where
  Adj i j := (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨ (i = 3 ∧ j = 4)
private instance : DecidableRel pent.Adj := fun _ _ => by unfold pent; infer_instance
private lemma pent_acyclic : pent.IsAcyclic :=
  Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 5).symm)
    (by decide +kernel : ∀ ⦃i j : Fin 5⦄, pent.Adj i j → i < j)

example : (∃! M : (graph pent).Subgraph, M.IsPerfectMatching) ∧
    ¬∃ c : Fin 5 → Bool, ∀ i j, if c i = c j then
      0 ≤ (biadjacency pent (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ i j else
      (biadjacency pent (fun _ => (1 : ℤ)) (fun _ _ => 1))⁻¹ i j ≤ 0 := by
  refine ⟨(unique_perfect_iff pent pent_acyclic.irrefl).mpr pent_acyclic, ?_⟩
  rintro ⟨c, h⟩
  have neg (i j : Fin 5) (e : walkSum pent (fun _ _ => (-1 : ℤ)) i j = -1) : c i ≠ c j := by
    intro eq; have impossible := h i j; rw [ite_eq_left eq, entry pent pent_acyclic] at impossible
    omega
  exact (by
    rintro (_|_) (_|_) (_|_) (_|_) (_|_) <;> simp :
    ∀ a b c d e : Bool, a ≠ c → b ≠ c → a ≠ d → d ≠ e → b ≠ e → False)
    _ _ _ _ _ (neg 0 2 (by decide +kernel)) (neg 1 2 (by decide +kernel))
    (neg 0 3 (by decide +kernel)) (neg 3 4 (by decide +kernel)) (neg 1 4 (by decide +kernel))

-- A directed two-cycle gives an alternative spanning matching. The empty contraction
-- has a unique empty matching and a determinant-one empty block.
example : let D : Digraph Bool := ⟨(· ≠ ·)⟩
    ¬∃! M : (graph D).Subgraph, M.IsPerfectMatching := by
  intro D; rw [unique_perfect_iff D (by simp [D])]; intro ac
  exact ac false ((Relation.TransGen.single (show D.Adj false true by decide)).tail (by decide))
example : (biadjacency (forward 0) (fun _ => (1 : ℤ)) (fun _ _ => 1)).det = 1 := Matrix.det_isEmpty

-- The two blocks have opposite orientations: in the diamond the right-to-left
-- entry from 0 to 3 is two, the reverse-label order in that block gives zero.
example : let M := ((graph diamond).adjMatrix ℤ)⁻¹
    M (.inr 0) (.inl 3) = 2 ∧ M (.inl 0) (.inr 3) = 0 ∧ M (.inr 0) (.inr 0) = 0 := by
  dsimp only; rw [adjacency_inverse diamond diamond_acyclic]
  simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
    Matrix.transpose_apply, Matrix.zero_apply, and_true]
  rw [← walkSum_eq_pathMatrix diamond diamond_acyclic]; decide +kernel

-- Double absolute inversion really recovers the original block even though an inverse
-- entry has magnitude two. Supply signs on the contraction and check their inequalities.
example : let B := biadjacency diamond (fun _ => (1 : ℤ)) (fun _ _ => 1)
    Matrix.of (fun i j => |((Matrix.of (fun u v => |B⁻¹ u v|))⁻¹) i j|) = B := by
  apply double_absolute_inverse diamond diamond_acyclic
  let c (i : Fin 4) := decide (i = 1 ∨ i = 2)
  refine ⟨c, fun i j => ?_⟩; rw [entry diamond diamond_acyclic]
  fin_cases i <;> fin_cases j <;> decide +kernel

-- A loop adds no edge to the simple matched graph, but contributes its weight to the arc matrix.
private def loop : Digraph Unit := ⟨fun _ _ => True⟩
private instance : DecidableRel loop.Adj := fun _ _ => isTrue trivial
example : biadjacency loop (fun _ => (1 : ℤ)) (fun _ _ => 2) () () = 3 := by decide +kernel
example : (graph loop).Adj (Sum.inl ()) (Sum.inr ()) := Or.inl rfl
