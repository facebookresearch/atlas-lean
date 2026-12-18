/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.BlockCubeRetraction
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestPermWordFamily

/-! # Consensus of cube rows is Hamming consensus

For each of the four move metrics, a family of cube rows has a center within `d` moves of every
row exactly when the family has a Hamming center within `d` of every vertex.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

variable {L : ℕ}

lemma within_mono_le (m : Move) {x y : List ℕ} {d d' : ℕ}
    (h : within (.moves m) x y d = true) (hd : d ≤ d') : within (.moves m) x y d' = true := by
  induction d' with
  | zero => rwa [Nat.le_zero.mp hd] at h
  | succ d' ih =>
    rcases Nat.lt_or_ge d (d' + 1) with h1 | h1
    · exact within_mono_budget m (ih (by omega))
    · rwa [show d = d' + 1 by omega] at h

lemma cubeDist_comm (σ τ : Fin L → Bool) : cubeDist σ τ = cubeDist τ σ := by
  unfold cubeDist
  congr 1
  apply Finset.filter_congr
  intro j _
  exact ne_comm

/-- **Cube consensus.** The rows `cube σ` (for `σ` in a nonempty list) have a center within `d`
moves of each of them, in any of the four move metrics, iff the vertices have a Hamming center
within `d`. -/
theorem accepts_cube_rows_iff (m : Move) (d : ℕ) (σ : Fin L → Bool)
    (σs : List (Fin L → Bool)) :
    accepts (.moves m) .closest none
        ((cube σ :: σs.map cube).map permWord, d) = true ↔
      ∃ t : Fin L → Bool, ∀ τ ∈ σ :: σs, cubeDist τ t ≤ d := by
  rw [accepts_permWord_family_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := cube_retraction c
    refine ⟨t, fun τ hτ => ht τ d ?_⟩
    apply within_blockInterchange_of_within m
    apply hc
    rcases List.mem_cons.mp hτ with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨τ, h, rfl⟩)
  · rintro ⟨t, ht⟩
    refine ⟨cube t, fun q hq => ?_⟩
    have key : ∀ τ, τ ∈ σ :: σs → within (.moves m) (permWord (cube t)) (permWord (cube τ)) d
        = true := by
      intro τ hτ
      refine within_mono_le m (within_cube_cube m t τ) ?_
      rw [cubeDist_comm]
      exact ht τ hτ
    rcases List.mem_cons.mp hq with rfl | h
    · exact key σ List.mem_cons_self
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp h
      exact key τ (List.mem_cons_of_mem _ hτ)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
