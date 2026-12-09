/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.RecombinationLoad
import Mathlib.Tactic.NormNum

/-!
# Tests for the recombination-load bound

A single-locus, two-allele instance with four individuals and recombination rate `r = 1/2`
on which the bound of `nonoptimal_count_after_recombination_le` holds with equality.
The optimal genotype is the constant-`false` one; individuals `0` and `1` carry it before
recombination and individuals `2` and `3` do not. Individuals `1` and `3` form the single
recombining pair: individual `1` copies the nonoptimal allele of individual `3`, so the
nonoptimal count grows from `2` to `3 = (1 + 1/2) * 2`. The instance exercises every case
the statement distinguishes: a nonparticipating optimal individual (`0`), a participating
optimal individual that becomes nonoptimal (`1`), a nonparticipating nonoptimal individual
(`2`), and a participating nonoptimal individual (`3`).
-/

namespace DomainsTest.Biology.RecombinationLoad

open WantedExt.Biology.RecombinationLoadWanted (nonoptimal_count_after_recombination_le)

/-- Genotypes before recombination: `0` and `1` are optimal, `2` and `3` are not. -/
private def beforeEx (i : Fin 4) : Fin 1 → Bool := fun _ => decide (2 ≤ i.val)

/-- Genotypes after recombination: only individual `0` keeps the optimal genotype. -/
private def afterEx (i : Fin 4) : Fin 1 → Bool := fun _ => decide (1 ≤ i.val)

/-- Individuals `1` and `3` participate in recombination. -/
private def participatesEx (i : Fin 4) : Prop := i = 1 ∨ i = 3

private instance decParticipatesEx : DecidablePred participatesEx :=
  fun i => inferInstanceAs (Decidable (i = 1 ∨ i = 3))

/-- The optimal genotype is the constant-`false` one. -/
private def gmaxEx : Fin 1 → Bool := fun _ => false

/-- Fitness with `gmaxEx` as the unique optimum: `1` there, `0` elsewhere. -/
private def wEx : (Fin 1 → Bool) → ℝ := fun g => if g = gmaxEx then 1 else 0

/-- The single recombining pair `((0, false) ↦ 1, (0, true) ↦ 3)`. -/
private def pairingEx : Fin 1 × Bool ≃ { i : Fin 4 // participatesEx i } where
  toFun := fun x => ⟨x.2.rec 1 3, by
    cases x with
    | mk _ b => cases b <;> first | exact Or.inl rfl | exact Or.inr rfl⟩
  invFun x :=
    if h1 : x.val = 1 then (0, false)
    else if h3 : x.val = 3 then (0, true)
    else False.elim ((fun h => h.elim h1 h3) x.property)
  left_inv := by decide
  right_inv := by decide

/-- Single-locus genotypes are determined by their value at locus `0`. -/
private theorem beforeEx_eq (g : Fin 1 → Bool) (i : Fin 4) :
    (beforeEx i = g) ↔ (beforeEx i 0 = g 0) := by
  constructor
  · intro h; rw [h]
  · intro h; funext l
    have hl : l = 0 := Fin.ext (Nat.lt_one_iff.mp l.isLt)
    rw [hl]; exact h

private theorem hmaxEx : ∀ g, wEx g ≤ wEx gmaxEx := by
  intro g
  have hself : wEx gmaxEx = 1 := by
    unfold wEx
    rw [ite_eq_left rfl]
  rw [hself]
  unfold wEx
  by_cases h : g = gmaxEx
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    norm_num

private theorem hinheritEx : ∀ (p : Fin 1) (b : Bool) (l : Fin 1),
    afterEx (pairingEx (p, b)).val l = beforeEx (pairingEx (p, false)).val l ∨
      afterEx (pairingEx (p, b)).val l = beforeEx (pairingEx (p, true)).val l := by
  decide

private theorem hunchEx : ∀ i : Fin 4, ¬participatesEx i → afterEx i = beforeEx i := by
  decide

/-- Exactly half of each genotype class participates. -/
private theorem hpartEx : ∀ g : Fin 1 → Bool,
    (Nat.card { i : Fin 4 // participatesEx i ∧ beforeEx i = g } : ℝ) =
      (1 / 2 : ℝ) * (Nat.card { i : Fin 4 // beforeEx i = g } : ℝ) := by
  intro g
  cases hg : g 0
  · have c1 : Nat.card { i : Fin 4 // participatesEx i ∧ beforeEx i = g } = 1 := by
      have e1 : { i : Fin 4 // participatesEx i ∧ beforeEx i = g } ≃
          { i : Fin 4 // participatesEx i ∧ beforeEx i 0 = false } :=
        { toFun := fun x => ⟨x.val, x.property.1, by
            have h := (beforeEx_eq g x.val).mp x.property.2
            rwa [hg] at h⟩
          invFun := fun y => ⟨y.val, y.property.1,
            (beforeEx_eq g y.val).mpr (by rw [hg]; exact y.property.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    have c2 : Nat.card { i : Fin 4 // beforeEx i = g } = 2 := by
      have e2 : { i : Fin 4 // beforeEx i = g } ≃
          { i : Fin 4 // beforeEx i 0 = false } :=
        { toFun := fun x => ⟨x.val, by
            have h := (beforeEx_eq g x.val).mp x.property
            rwa [hg] at h⟩
          invFun := fun y => ⟨y.val, (beforeEx_eq g y.val).mpr (by
            rw [hg]; exact y.property)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    rw [c1, c2]
    norm_num
  · have c1 : Nat.card { i : Fin 4 // participatesEx i ∧ beforeEx i = g } = 1 := by
      have e1 : { i : Fin 4 // participatesEx i ∧ beforeEx i = g } ≃
          { i : Fin 4 // participatesEx i ∧ beforeEx i 0 = true } :=
        { toFun := fun x => ⟨x.val, x.property.1, by
            have h := (beforeEx_eq g x.val).mp x.property.2
            rwa [hg] at h⟩
          invFun := fun y => ⟨y.val, y.property.1,
            (beforeEx_eq g y.val).mpr (by rw [hg]; exact y.property.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    have c2 : Nat.card { i : Fin 4 // beforeEx i = g } = 2 := by
      have e2 : { i : Fin 4 // beforeEx i = g } ≃
          { i : Fin 4 // beforeEx i 0 = true } :=
        { toFun := fun x => ⟨x.val, by
            have h := (beforeEx_eq g x.val).mp x.property
            rwa [hg] at h⟩
          invFun := fun y => ⟨y.val, (beforeEx_eq g y.val).mpr (by
            rw [hg]; exact y.property)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide
    rw [c1, c2]
    norm_num

private theorem beforeCardEx : Nat.card { i : Fin 4 // beforeEx i ≠ gmaxEx } = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private theorem afterCardEx : Nat.card { i : Fin 4 // afterEx i ≠ gmaxEx } = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The theorem applied to the concrete instance bounds the after-count by `3`. -/
private theorem bound_holds :
    (Nat.card { i : Fin 4 // afterEx i ≠ gmaxEx } : ℝ) ≤ 3 := by
  have h := nonoptimal_count_after_recombination_le (A := Bool) 1 4 1
    wEx gmaxEx hmaxEx (1 / 2) (by norm_num) (by norm_num)
    beforeEx afterEx participatesEx hpartEx pairingEx hinheritEx hunchEx
  have h3 : (1 + 1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 3 := by norm_num
  rw [beforeCardEx, h3] at h
  exact h

/-- The bound holds with equality: `3 = (1 + 1 / 2) * 2`. -/
private theorem bound_achieved :
    (Nat.card { i : Fin 4 // afterEx i ≠ gmaxEx } : ℝ) =
      (1 + 1 / 2) * (Nat.card { i : Fin 4 // beforeEx i ≠ gmaxEx } : ℝ) := by
  rw [afterCardEx, beforeCardEx]
  norm_num

/-- Individual `0`: nonparticipant, optimal before and after. -/
example : afterEx 0 = gmaxEx := by decide

/-- Individual `1`: participant, optimal before but nonoptimal after. -/
example : beforeEx 1 = gmaxEx ∧ afterEx 1 ≠ gmaxEx := by decide

/-- Individual `2`: nonparticipant, nonoptimal before and after. -/
example : beforeEx 2 ≠ gmaxEx ∧ afterEx 2 ≠ gmaxEx := by decide

/-- Individual `3`: participant, nonoptimal before and after. -/
example : beforeEx 3 ≠ gmaxEx ∧ afterEx 3 ≠ gmaxEx := by decide

/-- Exactly individuals `1` and `3` participate. -/
example : participatesEx 1 ∧ participatesEx 3 ∧ ¬participatesEx 0 ∧ ¬participatesEx 2 :=
  ⟨Or.inl rfl, Or.inr rfl, by decide, by decide⟩

end DomainsTest.Biology.RecombinationLoad
