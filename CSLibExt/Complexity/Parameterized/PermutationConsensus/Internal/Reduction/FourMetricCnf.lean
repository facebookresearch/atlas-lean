/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.HammingCnf
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockCubeCorrect

/-! # Closest permutation for the four move metrics is NP-hard from CNF-SAT

A CNF becomes the rows `cube σ` of the cube vertices `σ` of the binary rows of
`HammingCnf.hamRows`. For each of the swap, block interchange, transposition and short block
metrics, the instance is accepted exactly when the CNF is satisfiable.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open HammingCnf

variable {n : ℕ}

/-- The cube length of the Hamming rows of a CNF with `n` variables. -/
abbrev cubeLen (n : ℕ) : ℕ := (n + 1) * (2 * 2)

/-- Coordinates of the Hamming rows as the cube pairs. -/
def idxEquiv (n : ℕ) : Idx n ≃ Fin (cubeLen n) :=
  ((Equiv.refl (Fin (n + 1))).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- A Hamming row as a cube vertex. -/
def toCube (v : Vert n) : Fin (cubeLen n) → Bool := v ∘ (idxEquiv n).symm

lemma hdist_eq_cubeDist (c r : Vert n) : hdist c r = cubeDist (toCube c) (toCube r) := by
  unfold hdist cubeDist toCube
  apply Finset.card_equiv (idxEquiv n)
  intro x
  simp

/-- The permutation rows of a CNF. -/
noncomputable def permRows (n : ℕ) (φ : List (Cl n)) : List (List ℕ) :=
  (hamRows n φ).map fun v => permWord (cube (toCube v))

lemma toCube_surjective : Function.Surjective (toCube (n := n)) := by
  intro t
  exact ⟨t ∘ idxEquiv n, by funext j; simp [toCube]⟩

/-- **Closest permutation is NP-hard for the swap, block interchange, transposition and short
block metrics.** The rows `permRows n φ` with radius `2n + 2` are accepted by the closest
permutation problem exactly when the CNF `φ` is satisfiable. -/
theorem accepts_permRows_iff (m : Move) (φ : List (Cl n)) :
    accepts (.moves m) .closest none (permRows n φ, 2 * n + 2) = true ↔
      ∃ a : Fin n → Bool, ∀ cl ∈ φ, ∃ j, cl j = some (a j) := by
  rw [← hamRows_closest_iff]
  obtain ⟨tl, htl⟩ : ∃ tl, hamRows n φ = zeroV n :: tl := ⟨_, rfl⟩
  have key := accepts_cube_rows_iff m (2 * n + 2) (toCube (zeroV n)) (tl.map toCube)
  have hrows : permRows n φ =
      (cube (toCube (zeroV n)) :: (tl.map toCube).map cube).map permWord := by
    simp [permRows, htl, List.map_map, Function.comp_def]
  rw [hrows, key, htl]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨c, rfl⟩ := toCube_surjective t
    refine ⟨c, fun r hr => ?_⟩
    rw [hdist_eq_cubeDist, cubeDist_comm]
    apply ht
    rcases List.mem_cons.mp hr with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, h, rfl⟩)
  · rintro ⟨c, hc⟩
    refine ⟨toCube c, fun τ hτ => ?_⟩
    rcases List.mem_cons.mp hτ with rfl | h
    · rw [cubeDist_comm, ← hdist_eq_cubeDist]
      exact hc _ List.mem_cons_self
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      rw [cubeDist_comm, ← hdist_eq_cubeDist]
      exact hc _ (List.mem_cons_of_mem _ hr)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
