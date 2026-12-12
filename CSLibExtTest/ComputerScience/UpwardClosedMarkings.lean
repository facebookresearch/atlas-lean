/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.UpwardClosedMarkings
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for upward-closed sets of markings

A two-place net with no arcs tests
`Cslib.PlaceTransitionNet.upwardClosed_eq_iff_minimal` on two descriptions of one
non-degenerate upper set: the forward direction turns a direct set equality into
equal minimals, and every upper set over two places equals the upper closure of
its minimals by the reverse direction, instantiated on the concrete set.
-/

namespace CSLibExtTest.ComputerScience.UpwardClosedMarkings

private def testNet : Cslib.MarkedPlaceTransitionNet (Fin 2) Unit where
  nonempty := ⟨Sum.inl 0⟩
  input := fun _ _ => 0
  output := fun _ _ => 0
  initial := fun _ => 0

private theorem testNet_ordinary : testNet.toPlaceTransitionNet.IsOrdinary := by
  intro x y h
  cases x <;> cases y <;> simp_all [Cslib.PlaceTransitionNet.postset,
    Cslib.PlaceTransitionNet.weight, testNet]

private def S₁ : Set (Fin 2 → ℕ) := {M | 2 ≤ M 0 ∨ 1 ≤ M 1}

private def S₂ : Set (Fin 2 → ℕ) := {M | ![2, 0] ≤ M ∨ ![0, 1] ≤ M}

private theorem S₁_upper : IsUpperSet S₁ := by
  intro a b hle hmem
  simp only [S₁, Set.mem_ofPred_eq] at hmem ⊢
  rcases hmem with h | h
  · left
    exact le_trans h (hle 0)
  · right
    exact le_trans h (hle 1)

private theorem S₂_upper : IsUpperSet S₂ := by
  intro a b hle hmem
  simp only [S₂, Set.mem_ofPred_eq] at hmem ⊢
  rcases hmem with h | h
  · left
    exact le_trans h hle
  · right
    exact le_trans h hle

private theorem S₁_eq_S₂ : S₁ = S₂ := by
  ext M
  simp only [S₁, S₂, Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases h with h | h
    · left
      simp only [Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero]
      exact ⟨h, Nat.zero_le _⟩
    · right
      simp only [Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero]
      exact ⟨Nat.zero_le _, h⟩
  · intro h
    rcases h with h | h
    · left
      have h0 := h 0
      simpa using h0
    · right
      have h1 := h 1
      simpa using h1

/-- Forward direction on the concrete pair: equal sets have equal minimals. -/
example : ∀ M, Minimal (fun M' => M' ∈ S₁) M ↔
    Minimal (fun M' => M' ∈ S₂) M :=
  (Cslib.PlaceTransitionNet.upwardClosed_eq_iff_minimal testNet
    testNet_ordinary S₁ S₂ S₁_upper S₂_upper).mp S₁_eq_S₂

private def upperClosureOfMinimals (S : Set (Fin 2 → ℕ)) : Set (Fin 2 → ℕ) :=
  {M | ∃ m, Minimal (fun m' => m' ∈ S) m ∧ m ≤ M}

private theorem upperClosureOfMinimals_upper (S : Set (Fin 2 → ℕ)) :
    IsUpperSet (upperClosureOfMinimals S) := by
  intro a b hle hmem
  simp only [upperClosureOfMinimals, Set.mem_ofPred_eq] at hmem ⊢
  obtain ⟨m, hm_min, hm_le⟩ := hmem
  exact ⟨m, hm_min, le_trans hm_le hle⟩

/-- An upper set equals the upper closure of its minimals. -/
private theorem upper_eq_closure (S : Set (Fin 2 → ℕ)) (hS : IsUpperSet S) :
    S = upperClosureOfMinimals S := by
  have hmin : ∀ M, Minimal (fun M' => M' ∈ S) M ↔
      Minimal (fun M' => M' ∈ upperClosureOfMinimals S) M := by
    intro M
    constructor
    · intro hm
      constructor
      · simp only [upperClosureOfMinimals, Set.mem_ofPred_eq]
        exact ⟨M, hm, le_rfl⟩
      · intro M' hM' hle
        simp only [upperClosureOfMinimals, Set.mem_ofPred_eq] at hM'
        obtain ⟨m, hm_min, hm_le⟩ := hM'
        have hm_le_M : m ≤ M := le_trans hm_le hle
        have hM_le_m : M ≤ m := hm.2 hm_min.1 hm_le_M
        exact le_trans hM_le_m hm_le
    · intro hm'
      have hM_mem : M ∈ upperClosureOfMinimals S := hm'.1
      simp only [upperClosureOfMinimals, Set.mem_ofPred_eq] at hM_mem
      obtain ⟨m₀, hm₀_min, hm₀_le⟩ := hM_mem
      have hM_S : M ∈ S := hS hm₀_le hm₀_min.1
      constructor
      · exact hM_S
      · intro M' hM'_S hle
        obtain ⟨m, hm_le, hm_min⟩ :=
          exists_minimal_le_of_wellFoundedLT (fun M' => M' ∈ S) M' hM'_S
        have hm_S' : m ∈ upperClosureOfMinimals S := by
          simp only [upperClosureOfMinimals, Set.mem_ofPred_eq]
          exact ⟨m, hm_min, le_rfl⟩
        have hm_le_M : m ≤ M := le_trans hm_le hle
        have hM_le_m : M ≤ m := hm'.2 hm_S' hm_le_M
        exact le_trans hM_le_m hm_le
  exact (Cslib.PlaceTransitionNet.upwardClosed_eq_iff_minimal testNet
    testNet_ordinary S _ hS (upperClosureOfMinimals_upper S)).mpr hmin

/-- The corollary on the concrete non-degenerate upper set. -/
example : S₁ = upperClosureOfMinimals S₁ := upper_eq_closure S₁ S₁_upper

end CSLibExtTest.ComputerScience.UpwardClosedMarkings
