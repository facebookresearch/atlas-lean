/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Graph.ZeroForcingCertificates
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Hasse

open MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber (Forced)
open MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet (Observed)
open MetaMathlibExt.Combinatorics.ZeroForcing SimpleGraph Matrix Finset

-- Seed vertices 0, 1, 2 see respectively {3, 4}, {4, 5}, {3, 4, 5}. The other
-- side is a fort: all seeds are stuck, but the three binary parity checks on
-- the other side are independent, so no binary kernel witness can separate it.
private def rows (i j : Fin 6) : Prop :=
  (i = 0 ∧ (j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 4 ∨ j = 5)) ∨ (i = 2 ∧ 3 ≤ j)
private instance : DecidableRel rows := fun i j => by unfold rows; infer_instance
private abbrev board := fromRel rows
private def seeds : Finset (Fin 6) := {0, 1, 2}
private def white : Finset (Fin 6) := {3, 4, 5}

private lemma stalled (v : Fin 6) (mem : v ∈ white) : ¬Forced board seeds v := by
  apply (not_forced_iff_fort board seeds v).mpr
  refine ⟨(white : Set (Fin 6)), ⟨⟨3, by decide⟩, ?_⟩, Set.disjoint_left.mpr ?_, mem⟩
  · change ∀ i ∉ white, ∀ j ∈ white, board.Adj i j → ∃ k ∈ white, k ≠ j ∧ board.Adj i k
    decide +kernel
  · change ∀ ⦃i⦄, i ∈ seeds → i ∈ white → False; decide +kernel

example : (¬Forced board seeds 3) ∧
    (¬ ∃ (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) (x : Fin 6 → ZMod 2),
      board.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 ∧ (∀ i ∈ seeds, x i = 0) ∧ x 3 ≠ 0) ∧
    ∃ (A : Matrix (Fin 6) (Fin 6) ℚ) (x : Fin 6 → ℚ),
      board.HasOffDiagPattern A ∧ A.IsSymm ∧ A *ᵥ x = 0 ∧ (∀ i ∈ seeds, x i = 0) ∧ x 3 ≠ 0 := by
  have fail := stalled 3 (by decide)
  refine ⟨fail, ?_, (not_forced_iff_kernel_witness board seeds ⟨2, by decide, by decide⟩ 3).mp fail⟩
  rintro ⟨A, x, pat, sym, ker, van, nz⟩
  have parity := (board.binary_symmetric_kernel_iff x).mp ⟨A, pat, sym, ker⟩
  have obstruction : ∀ x : Fin 6 → ZMod 2, (∀ i ∈ seeds, x i = 0) →
      (∀ i, x i = 0 → Even ((board.neighborFinset i).filter (fun j => x j ≠ 0)).card) →
        x 3 = 0 := by
    decide +kernel
  exact nz (obstruction x van parity)

-- On a three-leaf star, the central seed power-dominates by its initial
-- neighborhood step. As an ordinary zero-forcing seed it cannot force even one leaf.
example : let G := starGraph (0 : Fin 4)
    (∀ v, Observed G {0} v) ∧ ¬Forced G {0} 1 := by
  dsimp only; constructor
  · intro v; by_cases eq : v = 0
    · exact .mem (by simp [eq])
    · exact .adj (mem_singleton_self 0) (starGraph_adj_center_iff.mpr (Ne.symm eq))
  · apply (not_forced_iff_fort _ _ _).mpr
    let F : Finset (Fin 4) := {1, 2, 3}
    refine ⟨(F : Set (Fin 4)), ⟨⟨1, by decide⟩, ?_⟩, Set.disjoint_left.mpr ?_, by decide⟩
    · change ∀ i ∉ F, ∀ j ∈ F, (starGraph 0).Adj i j → ∃ k ∈ F, k ≠ j ∧ (starGraph 0).Adj i k
      decide +kernel
    · simp [F]

-- Starting at one end of P₃ bounds the nullity of *every* patterned matrix,
-- even a nonsymmetric one over F₂, by one.
example {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (pat : (pathGraph 3).HasOffDiagPattern A) :
    Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 := by
  let S : Finset (Fin 3) := {0}
  have zero : Forced (pathGraph 3) S 0 := .init (by decide)
  have leaf : ∀ w : Fin 3, (pathGraph 3).Adj 0 w → w = 1 := by decide
  have one : Forced (pathGraph 3) S 1 := .force zero (by decide)
    (fun w adj ne => False.elim (ne (leaf w adj)))
  have two : Forced (pathGraph 3) S 2 := .force one (by decide) (fun w adj ne => by
    have eq := (by decide : ∀ w : Fin 3, (pathGraph 3).Adj 1 w → w ≠ 2 → w = 0) w adj ne
    exact eq ▸ zero)
  have all (v : Fin 3) : Forced (pathGraph 3) S v := by fin_cases v <;> assumption
  simpa [S] using nullity_le_of_forces (pathGraph 3) S A pat all
