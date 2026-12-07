/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ProposerOptimal
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Prod

/-! Finite cumulative-proposal deferred acceptance. The actual offer operator of the singles
model is iterated from no proposals, and reaches its least fixed point within |M|·|W| rounds.
This measures simultaneous rounds, not runtime; a round may generate many proposals. -/
@[expose] public section

namespace MathlibExt.GameTheory.Matching.RuralHospitals
open Function
variable {M W : Type*} [Fintype M] [Fintype W]

/-- The simultaneous cumulative proposal process has reached the least fixed point by the
number of potential pairs. Empty sides and incomplete lists are allowed. -/
theorem iterate_proposalStep_eq_proposals (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    (proposalStep mp wp)^[(Fintype.card M * Fintype.card W)] (∅
        : Set (M × W)) = proposals mp wp := by
  let F := proposalStep mp wp
  let Z : ℕ → Set (M × W) := fun n => F^[n] ∅
  have step (n : ℕ) : Z (n+1) = F (Z n) := Function.iterate_succ_apply' _ _ _
  have mono : Monotone Z := monotone_nat_of_le_succ (fun n => by
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih => exact (step n).symm ▸ ((step (n+1)).symm ▸ F.monotone ih))
  have fix_after {n : ℕ} (h : Z n = Z (n+1)) (k : ℕ) : Z (n+k) = Z n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ,step,ih,← step,h.symm]
  let N := Fintype.card M * Fintype.card W
  have fin : (Z N).ncard ≤ N := by simpa [N] using (Set.ncard_le_card (Z N))
  have stop : Z N = Z (N+1) := by
    by_contra hn
    have strict (i : ℕ) (hi : i ≤ N) : Z i ⊂ Z (i+1) := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨mono (Nat.le_succ _), fun e => hn ?_⟩
      have d := fix_after e (N-i)
      have d' := fix_after e (N-i+1)
      have en : i + (N-i) = N := by omega
      have en' : i + (N-i+1) = N+1 := by omega
      rw [en] at d
      rw [en'] at d'
      exact d.trans d'.symm
    have bound (k : ℕ) (hk : k ≤ N+1) : k ≤ (Z k).ncard := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact (ih (by omega)).trans_lt (Set.ncard_lt_ncard (strict k (by omega))
          (Set.toFinite _))
    have contra := bound (N+1) (by omega)
    have max : (Z (N+1)).ncard ≤ N := by simpa [N] using Set.ncard_le_card (Z (N+1))
    omega
  change Z N = F.lfp
  apply le_antisymm
  · have all_le (n : ℕ) : Z n ⊆ F.lfp := by
      induction n with
      | zero => exact Set.empty_subset _
      | succ n ih => rw [step, ← F.map_lfp]; exact F.monotone ih
    exact all_le N
  · exact F.lfp_le_fixed ((step N).symm.trans stop.symm)

end MathlibExt.GameTheory.Matching.RuralHospitals
