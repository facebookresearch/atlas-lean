/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackAdjacency
import Mathlib.Tactic.FinCases

/-!
# Reuse the vertex words of an RF adjacency query

When a vertex index is used in several tests, query adjacency using copies
of the two canonical indices. The checked key table and the caller's
original words remain available after the query.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Use the second pair of vertex stacks for the consuming adjacency query.**

Source: derived here. -/
def preservedAdjacencyStacks (k : Fin 12 ↪ K) : Fin 9 ↪ K where
  toFun i := k ⟨i.val + 2, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg (fun l : Fin 12 => l.val) (k.injective h)
    change i.val + 2 = j.val + 2 at he
    omega

/-- **Read the adjacency answer without consuming either vertex index.**

Source: derived here. -/
noncomputable def stackPreservedAdjacency (k : Fin 12 ↪ K) : Program K Bool :=
  bind (copy (k 0) (k 2) (k 11)) fun _ =>
    bind (copy (k 1) (k 3) (k 11)) fun _ => stackAdjacency (preservedAdjacencyStacks k)

/-- **Actual run for a store-preserving adjacency query in the original graph.**

Source: derived here. -/
theorem stackPreservedAdjacency_run (k : Fin 12 ↪ K) (S : Store K) (t : TreeCode)
    (u v : Fin t.1.length) (h0 : S (k 0) = encodeNat u.val) (h1 : S (k 1) = encodeNat v.val)
    (h8 : S (k 8) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 → S (k i) = []) :
    let L := (S (k 8)).length
    let N := (S (k 0)).length + (S (k 1)).length
    Works (stackPreservedAdjacency k) (2 * (S (k 0)).length + 2 +
      (2 * (S (k 1)).length + 2 + ((L + 1) * (2 * L + 6 * N + 11) + 3 * L + 12 * N + 24))) S
      (some (decide ((graph t).Adj u v), S)) := by
  let P := copy (k 0) (k 2) (k 11)
  let Q := copy (k 1) (k 3) (k 11)
  let R := stackAdjacency (preservedAdjacencyStacks k)
  let A := update S (k 2) (S (k 0))
  let B := update A (k 3) (S (k 1))
  have h2 := he 2 (by decide) (by decide)
  have h3 := he 3 (by decide) (by decide)
  have h11 := he 11 (by decide) (by decide)
  have hA {i : Fin 12} (hi : i ≠ 2) : A (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hB {i : Fin 12} (h₂ : i ≠ 2) (h₃ : i ≠ 3) : B (k i) = S (k i) :=
    (update_of_ne (k.injective.ne h₃) _ _).trans (hA h₂)
  have hp : Works P (2 * (S (k 0)).length + 2) S (some ((), A)) := by
    have h := copy_run (k 0) (k 2) (k 11) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h11
    simpa only [h2, List.append_nil] using h
  have hq : Works Q (2 * (S (k 1)).length + 2) A (some ((), B)) := by
    have h := copy_run (k 1) (k 3) (k 11) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) A ((hA (by decide)).trans h11)
    have ha₁ : A (k 1) = S (k 1) := hA (by decide)
    have ha₃ : A (k 3) = [] := (hA (by decide)).trans h3
    simpa only [ha₁, ha₃, List.append_nil] using h
  have hB2 : B (k 2) = S (k 0) :=
    (update_of_ne (k.injective.ne (by decide : (2 : Fin 12) ≠ 3)) _ _).trans (update_self _ _ _)
  have hB3 : B (k 3) = S (k 1) := update_self _ _ _
  have hB8 : B (k 8) = S (k 8) := hB (by decide) (by decide)
  have hEB (i : Fin 9) (h₀ : i ≠ 0) (h₁ : i ≠ 1) (h₆ : i ≠ 6) :
      B (preservedAdjacencyStacks k i) = [] := by
    fin_cases i <;> first
      | exact (h₀ rfl).elim
      | exact (h₁ rfl).elim
      | exact (h₆ rfl).elim
      | exact (hB (by decide) (by decide)).trans (he _ (by decide) (by decide))
  have h := stackAdjacency_run (preservedAdjacencyStacks k) B t u v
    (hB2.trans h0) (hB3.trans h1) (hB8.trans h8) hEB
  let L := (B (k 8)).length
  let N := (B (k 2)).length + (B (k 3)).length
  change Works R ((L + 1) * (2 * L + 6 * N + 11) + 3 * L + 12 * N + 24) B
    (some (decide ((graph t).Adj u v), setTwo B (k 2) (k 3) [] [])) at h
  have hStore : setTwo B (k 2) (k 3) [] [] = S := by
    funext j
    by_cases hx : j = k 2
    · subst j
      simp only [setTwo, update_of_ne (k.injective.ne (by decide : (2 : Fin 12) ≠ 3)),
        update_self, h2]
    by_cases hy : j = k 3
    · subst j
      simp only [setTwo, update_self, h3]
    simp only [setTwo, A, B, update_of_ne hx, update_of_ne hy]
  dsimp only [L, N] at h
  rw [hB2, hB3, hB8, hStore] at h
  exact bind_some (q := fun _ : Unit => bind Q fun _ => R) hp
    (bind_some (q := fun _ : Unit => R) hq h)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
