/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A four-way equilibrium at each integral ticket threshold -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PaidTicketEntry

/-- **Net return to buying tickets against a rival's ticket count.** Two participants
must each buy a positive whole number of tickets at unit price. Exactly one ticket
wins the whole prize $P$, with every ticket equally likely. A player's utility is its
expected prize minus its own purchase. No restriction is imposed on the size of a
unilateral ticket purchase other than positivity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
changes of action. The paid-ticket choice set and the prize are defined here. -/
def payoff (P : ℝ) (x y : ℕ) := P * x / (x + y) - x

/-- **An unbounded sequence of prize levels with four distinct pure equilibria.**
For every positive integer $k$ let the prize buy $4k+2$ tickets. Both participants
can independently choose either $k$ or $k+1$ at equilibrium. There are no other pure
equilibria, even allowing deviations to arbitrarily large purchases. Thus the same
prize and price support three distinct aggregate outlays, and either player can be
the strict favorite, although the two participants face identical odds and costs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, defines pure
strategic equilibrium. The four-way indifference family and its exhaustiveness are proved here. -/
theorem four (k : ℕ) (hk : 0 < k) :
    let P : ℝ := 4 * k + 2
    let best := fun x y : ℕ => 0<x ∧ ∀ z>0, payoff P z y ≤ payoff P x y
    ∀ x y, (best x y ∧ best y x) ↔ (x=k ∨ x=k + 1) ∧ (y=k ∨ y=k + 1) := by
  intro P best
  have cmp (x y z : ℕ) (yp : 0<y) : payoff P z y ≤ payoff P x y ↔
      0 ≤ ((x : ℝ) - z) * (P * y - ((x : ℝ) + y) * (z + y)) := by
    dsimp [payoff]; rw [div_sub', div_sub', div_le_div_iff₀] <;>
      first | positivity | (constructor <;> intro h <;> linarith only [h])
  have solve x y (ord : x≤y) (bx : best x y) (byy : best y x) :
      (x=k ∨ x=k + 1) ∧ (y=k ∨ y=k + 1) := by
    have xp := bx.1; have yp := byy.1
    have up := (cmp _ _ _ yp).1 (bx.2 (x + 1) (by omega)); push_cast at up
    have down (z : ℕ) (yz : y=z + 1) (zp : 0<z) := (cmp _ _ _ xp).1 (byy.2 z zp)
    rcases eq_or_lt_of_le ord with same|lt
    · subst y; have lo : k≤x := by
        by_contra! h; have hp : (x : ℝ)<k := by exact_mod_cast h
        dsimp [P] at up
        nlinarith only [up, mul_pos (sub_pos.mpr hp) (show (0 : ℝ)<x by positivity)]
      have hi : x≤k + 1 := by
        by_contra! h; obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero xp.ne'
        have d := down z rfl (by omega); dsimp [P] at d; push_cast at d
        have hz : (k : ℝ)<z := by exact_mod_cast (show k<z by omega)
        nlinarith only [d, mul_pos (sub_pos.mpr hz) (show (0 : ℝ)<z + 1 by positivity)]
      exact ⟨by omega, by omega⟩
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero yp.ne'
      have d := down z rfl (by omega); push_cast at up d
      have eq : z=x := by
        by_contra ne; have gap : (x : ℝ)<z := by exact_mod_cast (show x<z by omega)
        have a : P * (z + 1) ≤ (x + z + 1) * (x + z + 2 : ℝ) := by linarith only [up]
        have b : (x + z) * (x + z + 1 : ℝ) ≤ P * x := by linarith only [d]
        nlinarith only [mul_le_mul_of_nonneg_right a (show 0≤(x : ℝ) by positivity),
          mul_le_mul_of_nonneg_right b (show 0≤(z : ℝ) + 1 by positivity),
          mul_pos (sub_pos.mpr gap) (show 0<((x : ℝ) + z + 1) ^ 2 by positivity)]
      subst z; dsimp [P] at up d
      have kk : x=k := by
        rcases lt_trichotomy x k with l|e|l
        · have v : (x : ℝ)<k := by exact_mod_cast l
          nlinarith only [up, mul_pos (sub_pos.mpr v) (show (0 : ℝ)<x + 1 by positivity)]
        · exact e
        · have v : (k : ℝ)<x := by exact_mod_cast l
          nlinarith only [d, mul_pos (sub_pos.mpr v) (show (0 : ℝ)<x by positivity)]
      exact ⟨Or.inl kk, Or.inr (by omega)⟩
  have attain x y (ax : x=k ∨ x=k + 1) (ay : y=k ∨ y=k + 1) : best x y := by
    refine ⟨by omega, ?_⟩; intro z _; rw [cmp _ _ _ (by omega)]
    have lattice : 0 ≤ ((z : ℝ) - k) * ((z : ℝ) - (k + 1)) := by
      rcases le_or_gt z k with l|l
      · have h : (z : ℝ)≤k := by exact_mod_cast l
        apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
      · have h : (k : ℝ) + 1≤z := by exact_mod_cast (show k + 1≤z by omega)
        apply mul_nonneg <;> linarith
    rcases ax with a|a <;> rcases ay with b|b <;> subst x <;> subst y <;>
      dsimp [P] <;> push_cast <;>
      nlinarith only [mul_nonneg (show (0 : ℝ)≤2 * k by positivity) lattice, lattice]
  intro x y; constructor
  · rintro ⟨bx, byy⟩; rcases le_total x y with le|le
    · exact solve _ _ le bx byy
    · exact (solve _ _ le byy bx).symm
  · rintro ⟨a, b⟩; exact ⟨attain _ _ a b, attain _ _ b a⟩

end MathlibExt.GameTheory.PaidTicketEntry
