/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Realize

/-!
# The upper bound of the duality theorem

Every signed permutation other than the identity has a reversal that lowers `Φ` by one
(`exists_descent`): a safe reversal of an oriented gray edge if there is one, and otherwise the
reversal realizing the best move of the clearing calculus of `Hurdles`. Hence `π` sorts in `Φ(π)`
reversals (`sortable_phi`), and with the lower bound of `Duality` the reversal distance is `Φ`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

/-- **Merging two components**, for either order of the two components. -/
theorem exists_merge_reversal (h : SValid n π) (hno : ∀ t, ¬ IsOriented n π t)
    {A B : Finset (Fin (n + 1))} (hA : A ∈ unorientedComponents n π)
    (hB : B ∈ unorientedComponents n π) (hAB : A ≠ B) :
    ∃ i j, ∃ (hij : i ≤ j) (hj : j < n),
      numOrbits n π = numOrbits n (srevBlock π i j) + 2 ∧
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) ≤
        tau (points n π) ((unorientedComponents n π) \
          pathSet (points n π) (compFam n π) A B) := by
  have hW := ncFam_compFam h
  obtain ⟨tA, -, -, rfl⟩ := mem_unoriented.mp hA
  obtain ⟨tB, -, -, rfl⟩ := mem_unoriented.mp hB
  obtain ⟨x, hx, hxe⟩ := exists_even_point h tA
  obtain ⟨y, hy, hye⟩ := exists_even_point h tB
  have hxy : x ≠ y := by
    intro e
    subst e
    exact Finset.disjoint_left.mp (hW.disj _ (mem_compFam.mpr ⟨tA, rfl⟩) _
      (mem_compFam.mpr ⟨tB, rfl⟩) hAB) hx hy
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact exists_merge_reversal_ordered h hno hA hB hAB hx hy hxe hye hlt
  · rw [pathSet_comm]
    exact exists_merge_reversal_ordered h hno hB hA (Ne.symm hAB) hy hx hye hxe hlt

/-- A permutation all of whose gray edges are trivial is the identity. -/
theorem exists_nontrivial_of_ne (h : SValid n π) (hne : π ≠ (List.Icc 1 n).map Int.ofNat) :
    ∃ t, IsNontrivial n π t := by
  by_contra hall
  push Not at hall
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hG := matching_gray h
  have hfix : ∀ x, x < 2 * n + 2 → cycleStep n π x = x := by
    intro x hx
    have ht := hall (chdF n π x)
    unfold IsNontrivial at ht
    rw [not_not] at ht
    have hcn := chd_le h hx
    rw [left_eq, right_eq, chdF_val h hx, Nat.even_iff] at ht
    have hg : gray n π x = blk x := by
      rcases pos_eq_ep h hx with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, blk_eq] <;>
        split_ifs <;> omega
    rw [cycleStep_eq]
    change gray n π (blk x) = x
    rw [← hg, hG.inv _ hx]
  have hb : sbreaks n π = 0 := by
    have e := two_mul_sbreaks_add_fixCount h
    have hsub : fixPts (cycleStep n π) (2 * n + 2) = Finset.range (2 * n + 2) := by
      ext x
      rw [mem_fixPts, Finset.mem_range]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hfix x hx⟩⟩
    unfold fixCount at e
    rw [hsub, Finset.card_range] at e
    omega
  exact hne ((sbreaks_eq_zero_iff n π h).mp hb)

/-- **Every signed permutation other than the identity has a reversal that lowers `Φ`.** -/
theorem exists_descent (h : SValid n π) (hne : π ≠ (List.Icc 1 n).map Int.ofNat) :
    ∃ i j, ∃ (hij : i ≤ j) (hj : j < n), Phi n (srevBlock π i j) + 1 ≤ Phi n π := by
  classical
  have hW := ncFam_compFam h
  have e1 := bc_formula h
  by_cases hex : ∃ t, IsOriented n π t
  · obtain ⟨i, j, hij, hj, hr, hsub⟩ := exists_safe_reversal h hex
    refine ⟨i, j, hij, hj, ?_⟩
    have hv := valid_srev h hij hj
    have e2 := bc_formula hv
    have e3 := numOrbits_srev_of_reach h i j hij hj hr
    have t1 := tau_srev_le_untouched h hij hj hsub
    have t2 := tau_mono hW (unoriented_subset (n := n) (π := π))
      (𝒰₁ := untouchedFam n π i j) (fun K hK => (mem_untouchedFam.mp hK).1)
    unfold Phi
    omega
  · push Not at hex
    obtain ⟨t0, ht0⟩ := exists_nontrivial_of_ne h hne
    have hX0 : component n π t0 ∈ unorientedComponents n π :=
      mem_unoriented.mpr ⟨t0, ht0, fun s _ => hex s, rfl⟩
    rcases exists_move hW (unoriented_subset (n := n) (π := π)) ⟨_, hX0⟩ with
      ⟨X, hX, hlt⟩ | ⟨A, hA, B, hB, hAB, hlt⟩
    · obtain ⟨i, j, hij, hj, hn, ht⟩ := exists_cut_reversal h hex hX
      refine ⟨i, j, hij, hj, ?_⟩
      have hv := valid_srev h hij hj
      have e2 := bc_formula hv
      unfold Phi
      omega
    · obtain ⟨i, j, hij, hj, hn, ht⟩ := exists_merge_reversal h hex hA hB hAB
      refine ⟨i, j, hij, hj, ?_⟩
      have hv := valid_srev h hij hj
      have e2 := bc_formula hv
      unfold Phi
      omega

/-- **Upper bound.** Every signed permutation sorts in `Φ(π)` reversals. -/
theorem sortable_phi : ∀ (m : ℕ) (n : ℕ) (π : List ℤ), SValid n π → Phi n π = m →
    ∃ k ≤ m, SSortableIn k n π := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n π h hm
    by_cases hid : π = (List.Icc 1 n).map Int.ofNat
    · subst hid
      exact ⟨0, Nat.zero_le _, SSortableIn.done n⟩
    · obtain ⟨i, j, hij, hj, hlt⟩ := exists_descent h hid
      have hv := valid_srev h hij hj
      have hnn := phi_nonneg hv
      obtain ⟨k, hk, hs⟩ := ih (Phi n (srevBlock π i j)).toNat (by omega) n _ hv
        (Int.toNat_of_nonneg hnn).symm
      refine ⟨k + 1, by omega, ?_⟩
      exact SSortableIn.step k n π i j hij (by rw [SValid_length n π h]; exact hj) hs

/-- **The reversal distance is `Φ`.** -/
theorem sdist_eq_phi (h : SValid n π) : (sdist n π h : ℤ) = Phi n π := by
  have hspec : SSortableIn (sdist n π h) n π := Nat.find_spec (ssortable n π h)
  have hlow := phi_le_of_sortable hspec h
  obtain ⟨k, hk, hs⟩ := sortable_phi (Phi n π).toNat n π h (Int.toNat_of_nonneg (phi_nonneg h)).symm
  have hup : sdist n π h ≤ k := Nat.find_min' (ssortable n π h) hs
  have : ((Phi n π).toNat : ℤ) = Phi n π := Int.toNat_of_nonneg (phi_nonneg h)
  omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
