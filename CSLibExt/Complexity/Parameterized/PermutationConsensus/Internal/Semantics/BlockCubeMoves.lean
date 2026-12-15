/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockMetricIdentity

/-! # Adjacent swaps are legal moves of all four move metrics

The exchange of two adjacent letters is a move of every one of the four move metrics of the
consensus problems: swap, block interchange, transposition and short block move. Hence two rows
that differ in `d` disjoint adjacent pairs are within `d` moves of each other in each metric.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

lemma exchange_adjacent_mem_neighbors (m : Move) (x : List ℕ) (i : ℕ) (hi : i + 2 ≤ x.length) :
    x.take i ++ (x.drop (i + 1)).take 1 ++ (x.drop (i + 1)).take 0 ++ (x.drop i).take 1 ++
      x.drop (i + 2) ∈ neighbors m x := by
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
    List.mem_range'_1, List.pure_def]
  refine ⟨i, by omega, i + 1, ⟨by omega, by omega⟩, i + 1, ⟨by omega, by omega⟩, i + 2,
    ⟨by omega, by omega⟩, ?_⟩
  cases m <;> simp

/-- The exchange of the adjacent positions `i` and `i + 1` of a row of length `n`. -/
def adjSwap (n i : ℕ) (h : i + 2 ≤ n) : Perm (Fin n) :=
  blockPerm n i (i + 1) (i + 1) (i + 2) ⟨by omega, le_rfl, by omega, h⟩

lemma adjSwap_val (n i : ℕ) (h : i + 2 ≤ n) (t : Fin n) :
    (adjSwap n i h t).val = if t.val = i then i + 1 else if t.val = i + 1 then i else t.val := by
  simp only [adjSwap, blockPerm_val, blockSource]
  split_ifs <;> omega

lemma permWord_mul_adjSwap_mem_neighbors (m : Move) {n : ℕ} (p : Perm (Fin n)) (i : ℕ)
    (h : i + 2 ≤ n) : permWord (p * adjSwap n i h) ∈ neighbors m (permWord p) := by
  have h1 := exchange_adjacent_mem_neighbors m (permWord p) i (by rwa [length_permWord])
  have h2 := exchange_permWord (n := n) (i := i) (j := i + 1) (k := i + 1) (l := i + 2) p
    ⟨by omega, le_rfl, by omega, h⟩
  rw [adjSwap, ← h2]
  simpa using h1

variable {L : ℕ}

/-- The coordinates of a row of length `2 * L` as `L` pairs. -/
abbrev pairEquiv (L : ℕ) : Fin L × Fin 2 ≃ Fin (L * 2) := finProdFinEquiv

/-- Exchange the two members of the pairs selected by `σ`. -/
def flipPerm (σ : Fin L → Bool) : Perm (Fin L × Fin 2) :=
  Equiv.prodCongrRight fun a => if σ a then Equiv.swap (0 : Fin 2) 1 else Equiv.refl _

/-- The row of the cube vertex `σ`: the identity row with the letters of the pairs selected by
`σ` exchanged. -/
def cube (σ : Fin L → Bool) : Perm (Fin (L * 2)) := (pairEquiv L).permCongr (flipPerm σ)

lemma cube_apply (σ : Fin L → Bool) (a : Fin L) (u : Fin 2) :
    cube σ (pairEquiv L (a, u)) =
      pairEquiv L (a, if σ a then Equiv.swap (0 : Fin 2) 1 u else u) := by
  simp only [cube, flipPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.prodCongrRight_apply]
  split_ifs <;> simp

lemma pairEquiv_val (a : Fin L) (u : Fin 2) : (pairEquiv L (a, u)).val = u.val + 2 * a.val := by
  simp [pairEquiv, finProdFinEquiv]

lemma adjSwap_pair (j a : Fin L) (u : Fin 2) :
    adjSwap (L * 2) (2 * j.val) (by omega) (pairEquiv L (a, u)) =
      pairEquiv L (a, if a = j then Equiv.swap (0 : Fin 2) 1 u else u) := by
  apply Fin.ext
  rw [adjSwap_val, pairEquiv_val]
  by_cases hj : a = j
  · subst hj
    fin_cases u <;> simp <;> omega
  · have hv : a.val ≠ j.val := fun e => hj (Fin.ext e)
    simp only [hj, ↓reduceIte, pairEquiv_val]
    have h1 : ¬ (u.val + 2 * a.val = 2 * j.val) := by omega
    have h2 : ¬ (u.val + 2 * a.val = 2 * j.val + 1) := by omega
    simp [h1, h2]

lemma cube_update (σ : Fin L → Bool) (j : Fin L) :
    cube (Function.update σ j (!σ j)) = cube σ * adjSwap (L * 2) (2 * j.val) (by omega) := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨a, u⟩, rfl⟩ := (pairEquiv L).surjective i
  rw [Perm.mul_apply, adjSwap_pair, cube_apply, cube_apply]
  by_cases hj : a = j
  · subst hj
    cases hs : σ a <;> fin_cases u <;> simp
  · simp [hj]

lemma within_zero_iff (m : Move) (x y : List ℕ) :
    within (.moves m) x y 0 = true ↔ x = y := by
  simp [within]

lemma within_succ_iff' (m : Move) (x y : List ℕ) (d : ℕ) :
    within (.moves m) x y (d + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors m x, within (.moves m) z y d = true := by
  simp [within]

lemma within_of_mem_neighbors {m : Move} {x z : List ℕ} (h : z ∈ neighbors m x) :
    within (.moves m) x z 1 = true :=
  (within_succ_iff' m x z 0).mpr (Or.inr ⟨z, h, (within_zero_iff m z z).mpr rfl⟩)

lemma within_mono_budget (m : Move) {x y : List ℕ} {d : ℕ}
    (h : within (.moves m) x y d = true) : within (.moves m) x y (d + 1) = true := by
  induction d generalizing x with
  | zero => exact (within_succ_iff' m x y 0).mpr (Or.inl ((within_zero_iff m x y).mp h))
  | succ d ih =>
    rcases (within_succ_iff' m x y d).mp h with he | ⟨z, hz, hzy⟩
    · exact (within_succ_iff' m x y (d + 1)).mpr (Or.inl he)
    · exact (within_succ_iff' m x y (d + 1)).mpr (Or.inr ⟨z, hz, ih hzy⟩)

lemma within_trans (m : Move) {x y z : List ℕ} {d e : ℕ}
    (hxy : within (.moves m) x y d = true) (hyz : within (.moves m) y z e = true) :
    within (.moves m) x z (d + e) = true := by
  induction d generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rwa [(within_zero_iff m x y).mp hxy]
  | succ d ih =>
    rcases (within_succ_iff' m x y d).mp hxy with he | ⟨w, hw, hwy⟩
    · subst he
      have : within (.moves m) x z (e + (d + 1)) = true := by
        induction (d + 1) with
        | zero => simpa using hyz
        | succ k ihk => exact within_mono_budget m ihk
      simpa [Nat.add_comm] using this
    · have := ih hwy
      rw [Nat.succ_add]
      exact (within_succ_iff' m x z (d + e)).mpr (Or.inr ⟨w, hw, this⟩)

lemma neighbors_subset_blockInterchange (m : Move) (x : List ℕ) :
    neighbors m x ⊆ neighbors .blockInterchange x := by
  intro y hy
  simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
    List.mem_range'_1, List.pure_def] at hy ⊢
  obtain ⟨i, hi, j, hj, k, hk, l, hl, hy⟩ := hy
  refine ⟨i, hi, j, hj, k, hk, l, hl, ?_⟩
  cases m <;> simp_all

lemma within_blockInterchange_of_within (m : Move) {x y : List ℕ} {d : ℕ}
    (h : within (.moves m) x y d = true) : within (.moves .blockInterchange) x y d = true := by
  induction d generalizing x with
  | zero => exact (within_zero_iff _ x y).mpr ((within_zero_iff m x y).mp h)
  | succ d ih =>
    rcases (within_succ_iff' m x y d).mp h with he | ⟨z, hz, hzy⟩
    · exact (within_succ_iff' _ x y d).mpr (Or.inl he)
    · exact (within_succ_iff' _ x y d).mpr
        (Or.inr ⟨z, neighbors_subset_blockInterchange m x hz, ih hzy⟩)

/-- The number of pairs in which two cube vertices differ. -/
def cubeDist (σ τ : Fin L → Bool) : ℕ := (Finset.univ.filter fun j => σ j ≠ τ j).card

/-- Flip the pairs in `D`. -/
def flipOn (D : Finset (Fin L)) (σ : Fin L → Bool) : Fin L → Bool :=
  fun j => if j ∈ D then !σ j else σ j

lemma within_cube_flipOn (m : Move) (σ : Fin L → Bool) (D : Finset (Fin L)) :
    within (.moves m) (permWord (cube σ)) (permWord (cube (flipOn D σ))) D.card = true := by
  induction D using Finset.induction_on with
  | empty =>
    have : flipOn (∅ : Finset (Fin L)) σ = σ := by funext j; simp [flipOn]
    rw [this]
    exact (within_zero_iff m _ _).mpr rfl
  | insert a D ha ih =>
    have hupd : flipOn (insert a D) σ = Function.update (flipOn D σ) a (!flipOn D σ a) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [flipOn, Function.update, ha]
      · simp [flipOn, Function.update, hj]
    have hstep : permWord (cube (flipOn (insert a D) σ)) ∈
        neighbors m (permWord (cube (flipOn D σ))) := by
      rw [hupd, cube_update]
      exact permWord_mul_adjSwap_mem_neighbors m _ _ _
    have := within_trans m ih (within_of_mem_neighbors hstep)
    rwa [Finset.card_insert_of_notMem ha]

lemma within_cube_cube (m : Move) (σ τ : Fin L → Bool) :
    within (.moves m) (permWord (cube σ)) (permWord (cube τ)) (cubeDist σ τ) = true := by
  have h := within_cube_flipOn m σ (Finset.univ.filter fun j => σ j ≠ τ j)
  have hτ : flipOn (Finset.univ.filter fun j => σ j ≠ τ j) σ = τ := by
    funext j
    cases hσ : σ j <;> cases hτ : τ j <;> simp [flipOn, hσ, hτ]
  rw [hτ] at h
  exact h

end Cslib.Complexity.PermutationConsensus.ClosestSearch
