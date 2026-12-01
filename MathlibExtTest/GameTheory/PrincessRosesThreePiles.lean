/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PrincessRosesThreePiles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! # Small-position regressions for three-pile Princess and the Roses -/

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- For at most three roses, the hand-computed table depends on the total
-- and the number of occupied piles, not on Friedman's parity formula.
private def smallValue (p : Fin 3 → ℕ) : ℕ :=
  let total := p 0 + p 1 + p 2
  let largest := max (p 0) (max (p 1) (p 2))
  if total ≤ 1 then total
  else if total = 2 then (if largest = 2 then 0 else 2)
  else if largest = 3 then 1 else if largest = 2 then 3 else 0

private abbrev takes (p q : Fin 3 → ℕ) : Prop :=
  (q 0 ≤ p 0 ∧ p 0 ≤ q 0 + 1) ∧ (q 1 ≤ p 1 ∧ p 1 ≤ q 1 + 1) ∧
    (q 2 ≤ p 2 ∧ p 2 ≤ q 2 + 1) ∧ q 0 + q 1 + q 2 < p 0 + p 1 + p 2 ∧
      p 0 + p 1 + p 2 ≤ q 0 + q 1 + q 2 + 2

-- Check the finite table using only arithmetic, not definitions from ATLAS.
private theorem smallTable : ∀ (a b c : Fin 4), a.val + b.val + c.val ≤ 3 →
    (∀ x y z : Fin 4,
      takes ![a.val, b.val, c.val] ![x.val, y.val, z.val] →
      smallValue ![x.val, y.val, z.val] ≠ smallValue ![a.val, b.val, c.val]) ∧
    ∀ m : Fin 4, m.val < smallValue ![a.val, b.val, c.val] →
      ∃ x y z : Fin 4, takes ![a.val, b.val, c.val] ![x.val, y.val, z.val] ∧
        smallValue ![x.val, y.val, z.val] = m.val := by decide

private theorem smallValue_eq (p : Fin 3 → ℕ) (n : ℕ) (h : p 0 + p 1 + p 2 ≤ 3) :
    Equiv (princessRoses p) (nimHeap n) ↔ n = smallValue p := by
  have htakes (q : Fin 3 → ℕ) :
      ((∀ i, q i ≤ p i ∧ p i ≤ q i + 1) ∧
        (∑ i, q i) < (∑ i, p i) ∧ (∑ i, p i) ≤ (∑ i, q i) + 2) ↔ takes p q := by
    simp only [takes, Fin.forall_fin_succ, Fin.sum_univ_three, Fin.forall_fin_zero, and_true,
      and_assoc]
    rfl
  rw [princessRoses_equiv_nimHeap_iff_mex_options]
  simp_rw [htakes]
  have vec (q : Fin 3 → ℕ) : ![q 0, q 1, q 2] = q := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨hex, hreach⟩ := smallTable ⟨p 0, by omega⟩ ⟨p 1, by omega⟩ ⟨p 2, by omega⟩ h
  simp only [vec] at hex hreach
  have noRepeat (q : Fin 3 → ℕ) (hq : takes p q) : smallValue q ≠ smallValue p := by
    have := hex ⟨q 0, by unfold takes at hq; omega⟩ ⟨q 1, by unfold takes at hq; omega⟩
      ⟨q 2, by unfold takes at hq; omega⟩
    simpa only [vec] using this hq
  have reaches (m : ℕ) (hm : m < smallValue p) : ∃ q, takes p q ∧ smallValue q = m := by
    have hm4 : m < 4 := by
      dsimp only [smallValue] at hm
      split_ifs at hm <;> omega
    obtain ⟨x, y, z, hxyz, hv⟩ := hreach ⟨m, hm4⟩ hm
    exact ⟨![x.val, y.val, z.val], hxyz, hv⟩
  constructor
  · rintro ⟨avoid, reach⟩
    rcases lt_trichotomy n (smallValue p) with hn | hn | hn
    · obtain ⟨q, hq, hv⟩ := reaches n hn
      exact (avoid q hq ((smallValue_eq q n (by unfold takes at hq; omega)).mpr hv.symm)).elim
    · exact hn
    · obtain ⟨q, hq, hv⟩ := reach _ hn
      exact (noRepeat q hq ((smallValue_eq q _ (by unfold takes at hq; omega)).mp hv).symm).elim
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro q hq heq
      exact noRepeat q hq ((smallValue_eq q _ (by unfold takes at hq; omega)).mp heq).symm
    · intro m hm
      obtain ⟨q, hq, hv⟩ := reaches m hm
      exact ⟨q, hq, (smallValue_eq q m (by unfold takes at hq; omega)).mpr hv.symm⟩
termination_by p 0 + p 1 + p 2
decreasing_by all_goals exact hq.2.2.2.1

-- All four values, including no move, a tie between the top two piles, and a
-- nonterminal zero value at a three-way tie. Move labels are not normalized.
example : Equiv (princessRoses ![0, 0, 0]) (nimHeap 0) := (smallValue_eq _ _ (by decide)).mpr rfl
example : Equiv (princessRoses ![1, 0, 0]) (nimHeap 1) := (smallValue_eq _ _ (by decide)).mpr rfl
example : Equiv (princessRoses ![1, 1, 0]) (nimHeap 2) := (smallValue_eq _ _ (by decide)).mpr rfl
example : Equiv (princessRoses ![2, 1, 0]) (nimHeap 3) := (smallValue_eq _ _ (by decide)).mpr rfl
example : Equiv (princessRoses ![1, 1, 1]) (nimHeap 0) := (smallValue_eq _ _ (by decide)).mpr rfl
example : Equiv (princessRoses ![0, 1, 2]) (nimHeap 3) := (smallValue_eq _ _ (by decide)).mpr rfl

-- The top two piles start tied. A decrement in the first pile makes the swap necessary.
example : Antitone (![2, 2, 1] ∘ Equiv.swap (0 : Fin 3) 1) ∧
    Antitone (![1, 2, 1] ∘ Equiv.swap (0 : Fin 3) 1) := by
  unfold Antitone
  decide

example : ∃ σ : Equiv.Perm (Fin 3), Antitone (![2, 2, 1] ∘ σ) ∧ Antitone (![1, 2, 1] ∘ σ) :=
  exists_antitone_comp_perm_of_le_add_one (by decide)

-- Client check of the public theorem at a position with no empty piles.
example : Equiv (princessRoses ![4, 3, 2]) (nimHeap 3) :=
  princessRoses_three_piles_equiv_nimHeap 4 3 2 (by decide) (by decide)
