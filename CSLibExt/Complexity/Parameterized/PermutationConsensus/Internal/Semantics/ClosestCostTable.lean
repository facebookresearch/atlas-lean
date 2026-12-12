/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPatternSearch
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestOrderedPattern
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestCycleComputation
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Closest Cost Table -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function

-- In the extended alphabet, choose a fresh label n+i for every unassigned
-- slot. Evaluating its inverse action only requires a scan of the k slots.
def patternAt {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n)) (x : Fin n ⊕ Fin k) :
    Fin n ⊕ Fin k :=
  ((List.finRange k).find? (fun i => decide (label p i = x))).elim x (fun i => label p (a i))

lemma patternAt_eq {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n))
    (r : Fin k ↪ Fin n) (h : Compatible p r) (x : Fin n ⊕ Fin k) :
    patternAt a p x = a.viaEmbedding (labelEmbedding p r h) x := by
  let pred (i : Fin k) := decide (label p i = x)
  cases hf : (List.finRange k).find? pred with
  | none =>
    have hx : x ∉ Set.range (labelEmbedding p r h) := by
      rintro ⟨i,hi⟩
      exact (List.find?_eq_none.mp hf) i (List.mem_finRange i) (decide_eq_true_eq.mpr hi)
    change Option.elim ((List.finRange k).find? pred) x (fun i => label p (a i)) = _
    rw [hf,Option.elim_none,viaEmbedding_apply_of_notMem _ _ _ hx]
  | some i =>
    have hpred : pred i = true := List.find?_some hf
    have hi : labelEmbedding p r h i = x := decide_eq_true_eq.mp hpred
    change Option.elim ((List.finRange k).find? pred) x (fun j => label p (a j)) = _
    rw [hf,Option.elim_some,← hi,viaEmbedding_apply]
    rfl

def relativeTableAt {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n))
    (B : Perm (Fin n ⊕ Fin k)) (x : Fin (n + k)) : Fin (n+k) :=
  finSumFinEquiv (patternAt a⁻¹ p (B (finSumFinEquiv.symm x)))

lemma sumCongr_refl_eq_viaEmbedding {α β : Type*} (p : Perm α) :
    Equiv.sumCongr p (Equiv.refl β) = p.viaEmbedding Embedding.inl := by
  ext x
  cases x with
  | inl i => exact (viaEmbedding_apply p Embedding.inl i).symm
  | inr j =>
    exact (viaEmbedding_apply_of_notMem p Embedding.inl (.inr j) (by rintro ⟨i,hi⟩; cases hi)).symm

lemma relativeTableAt_eq {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n))
    (B : Perm (Fin n ⊕ Fin k)) (r : Fin k ↪ Fin n) (h : Compatible p r) :
    relativeTableAt a p B =
      (((a.viaEmbedding (labelEmbedding p r h))⁻¹ * B).viaEmbedding
        (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)).toEmbedding : Perm (Fin (n+k))) := by
  funext x
  obtain ⟨z,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)).surjective x
  unfold relativeTableAt
  rw [symm_apply_apply, patternAt_eq a⁻¹ p r h,
    ← viaEmbeddingHom_apply, map_inv, viaEmbeddingHom_apply]
  let P := (a.viaEmbedding (labelEmbedding p r h))⁻¹ * B
  change finSumFinEquiv.toEmbedding (P z) =
    P.viaEmbedding (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)).toEmbedding
      (finSumFinEquiv.toEmbedding z)
  exact (viaEmbedding_apply P _ z).symm

-- Evaluate the successor map only as an ordinary function; its bijectivity is
-- needed for correctness, not by the code that counts orbit minima.
def countFromTable {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  n - (Finset.univ.filter fun i =>
    (List.range n).all (fun t => decide (i ≤ (f^[t]) i))).card

lemma countFromTable_eq {n : ℕ} (p : Perm (Fin n)) : countFromTable p = moveCount p := by
  rw [← executableMoveCount_eq, executableMoveCount, countFromTable]
  simp only [cycleHeads, orbitPrefix, Perm.coe_pow, List.all_map, Function.comp_def]

def tableCost {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n))
    (B : Perm (Fin n ⊕ Fin k)) : ℕ := countFromTable (relativeTableAt a p B)

lemma tableCost_eq {n k : ℕ} (a : Perm (Fin k)) (p : Fin k → Option (Fin n))
    (B : Perm (Fin n ⊕ Fin k)) (r : Fin k ↪ Fin n) (h : Compatible p r) :
    tableCost a p B = assignmentCost a B p r h := by
  rw [tableCost, relativeTableAt_eq a p B r h, countFromTable_eq, moveCount_viaEmbedding]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
