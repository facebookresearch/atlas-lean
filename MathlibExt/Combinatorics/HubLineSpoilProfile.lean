/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Threshold failures on lines sharing a center

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Theorem 7.42 and Algorithm 7.43, pp. 245–246. Vadhan queries points along lines through a
target for local correction. These quota certificates count corruption locations on distinct
petals; crossing a threshold is not a claim that interpolation actually returns a wrong symbol.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.HubLineSpoilProfile
open Finset
variable {J : Type*} [Fintype J]

/-- **Off-center cost to reach a line quota.** If the common point is damaged,
subtract one from each requested line's error threshold, with the result truncated at
zero. Otherwise all required corruptions must be private to that line.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Theorem 7.42 and Algorithm 7.43, pp. 245–246. Vadhan restricts a word to lines through a
target. This model counts errors on distinct off-center positions, with a separate bit for the
shared center. -/
def need (h : Bool) (t : ℕ) := t-h.toNat

/-- **Least damage for prescribed line failures with a shared center.** Let there
be finitely many lines, each with its stated number of disjoint private positions and one
common point. To reach the thresholds on a specified family, fix whether the common point
is damaged. Every required residual quota must fit its own line, and the least total
budget is precisely their sum plus the shared-point charge. The constructed pattern uses
no private positions on other lines. Allowing either center decision takes the union of
the two feasibility criteria, including impossible quotas or thresholds equal to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Theorem 7.42 and Algorithm 7.43, pp. 245–246. Vadhan studies a randomized line corrector.
Here a failure means only that a supplied combinatorial error threshold is reached. Crossing it
is not identified with actual decoder failure. -/
theorem profile (s t : J → ℕ) (T : Finset J) (b : ℕ) :
    let feasible := fun h : Bool ↦ (∀ j ∈ T,need h (t j) ≤ s j) ∧
      h.toNat+(∑ j ∈ T,need h (t j)) ≤ b
    let spoils := fun (h : Bool) (E : (j : J) → Finset (Fin (s j))) ↦
      (∀ j ∈ T,t j ≤ (E j).card+h.toNat) ∧ h.toNat+(∑ j,(E j).card) ≤ b
    (∀ h,(∃ E,spoils h E) ↔ feasible h) ∧
      (∀ h,feasible h → ∃ E,spoils h E ∧ (∀ j ∉ T,E j=∅) ∧
        (∑ j,(E j).card)=∑ j ∈ T,need h (t j)) ∧
      ((∃ h E,spoils h E) ↔ feasible false ∨ feasible true) := by
  classical
  intro feasible spoils
  have construct (h : Bool) (ok : feasible h) : ∃ E,spoils h E ∧ (∀ j ∉ T,E j=∅) ∧
      (∑ j,(E j).card)=∑ j ∈ T,need h (t j) := by
    let E := fun j ↦ if j ∈ T then univ.filter (fun i : Fin (s j) ↦ i.val<need h (t j)) else ∅
    have cnt j (hj : j ∈ T) : (E j).card=need h (t j) := by
      have e : (univ.filter (fun i : Fin (s j) ↦ i.val<need h (t j))).card=need h (t j) := by
        let k := need h (t j); let inc : Fin k ↪ Fin (s j) :=
          Fin.castLEEmb (ok.1 j hj)
        have sets : univ.filter (fun i : Fin (s j) ↦ i.val<k)=univ.map inc := by
          ext i; constructor
          · intro z; have hi := (mem_filter.mp z).2
            exact mem_map.mpr ⟨⟨i.val,hi⟩,mem_univ _,rfl⟩
          · intro z; obtain ⟨x,_,rfl⟩ := mem_map.mp z; exact mem_filter.mpr ⟨mem_univ _,x.isLt⟩
        rw [sets,card_map,card_univ,Fintype.card_fin]
      simpa only [E,ite_eq_left hj] using e
    have outside j (hj : j ∉ T) : E j=∅ := by simp [E,hj]
    have sum : (∑ j,(E j).card)=∑ j ∈ T,need h (t j) := by
      have part j : (E j).card=if j ∈ T then need h (t j) else 0 := by
        by_cases mem : j ∈ T
        · simpa only [ite_eq_left mem] using cnt j mem
        · simp [outside j mem,mem]
      simp_rw [part,← sum_filter]; simp
    refine ⟨E,⟨?_,sum ▸ ok.2⟩,outside,sum⟩; intro j hj; rw [cnt j hj]; dsimp [need]; omega
  have both (h : Bool) : (∃ E,spoils h E) ↔ feasible h := by
    constructor
    · rintro ⟨E,hit,budget⟩; have hb j (hj : j ∈ T) : need h (t j) ≤ (E j).card := by
        have := hit j hj; dsimp [need]; omega
      refine ⟨fun j hj ↦ (hb j hj).trans ((card_le_univ _).trans_eq (Fintype.card_fin _)),?_⟩
      have a := sum_le_sum hb
      have d := sum_le_univ_sum_of_nonneg (s := T) (f := fun j ↦ (E j).card)
        (fun _ ↦ Nat.zero_le _)
      omega
    · intro ok; obtain ⟨E,e,_⟩ := construct h ok; exact ⟨E,e⟩
  refine ⟨both,construct,?_⟩; simp_rw [both]; exact Bool.exists_bool

end MathlibExt.Combinatorics.HubLineSpoilProfile
