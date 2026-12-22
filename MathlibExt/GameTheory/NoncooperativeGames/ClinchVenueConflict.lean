/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Playing the shortest series versus winning it at home -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ClinchVenueConflict
open Finset

/-- **Number of wins in the first $k$ dates of a five-game outcome.** The least
significant bit represents the first scheduled date. A one in an outcome means that
the focal club wins; a one in a venue mask means it plays at home. One may draw all
five potential outcomes even if the champion is known before the last date.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, uses expected payoffs
for randomized play. The finite season and its two scheduling objectives are defined here. -/
def count (v : Fin 32) (k : ℕ) := ((range k).filter (fun i => v.val.testBit i)).card

/-- **The unique shortest schedule cannot maximize the chance of a home celebration.**
The focal club has three home dates and two away dates. At either venue the host's
win odds are $1+r$ against one, independently, with $r>0$. Stopping at the third
win for either side, all calendars give the same chance of the focal club winning.
Putting its three home dates first uniquely minimizes expected games played. Putting
them last uniquely maximizes the probability that it clinches on its own court. The
comparison uses the actual clinch date, not the location of a hypothetical fifth game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, discusses expectation
over random choices. The common championship chance and opposing optima are derived here. -/
theorem calendars (r : ℝ) (adv : 0 < r) :
    let legal := fun h : Fin 32 => count h 5=3
    let stop := fun v => if count v 3=0 ∨ count v 3=3 then 3 else
      if count v 4≤1 ∨ 3≤count v 4 then 4 else 5
    let title := fun v => decide (3≤count v 5)
    let home := fun (h v : Fin 32) => (title v && h.val.testBit (stop v - 1)).toNat
    let hits := fun (h v : Fin 32) => ((range 5).filter
      (fun i => decide (h.val.testBit i=v.val.testBit i))).card
    let E := fun h (f : Fin 32 → ℕ) => (∑ v : Fin 32, (1 + r) ^ hits h v * (f v : ℝ)) / (2 + r) ^ 5
    ∀ h, legal h → E h (fun v => (title v).toNat)=E 7 (fun v => (title v).toNat) ∧
      E 7 stop≤E h stop ∧ (E 7 stop=E h stop ↔ h=7) ∧
      E h (home h)≤E 28 (home 28) ∧ (E h (home h)=E 28 (home 28) ↔ h=28) := by
  intro legal stop title home hits E
  let W := fun (h : Fin 32) (f : Fin 32 → ℕ) (j : Fin 6) =>
    ∑ v : Fin 32, (hits h v).choose j.val * f v
  have expand (k : ℕ) (le : k≤5) : (1 + r) ^ k=∑ j : Fin 6, (k.choose j.val : ℝ) * r ^ j.val := by
    interval_cases k <;> simp [Fin.sum_univ_succ, Nat.choose] <;> ring
  have price h f : E h f=(∑ j : Fin 6, (W h f j : ℝ) * r ^ j.val) / (2 + r) ^ 5 := by
    dsimp only [E]; congr 1
    have term v : (1 + r) ^ hits h v * (f v : ℝ)=
        ∑ j : Fin 6, ((hits h v).choose j.val : ℝ) * (f v : ℝ) * r ^ j.val := by
      have le : hits h v≤5 := (card_filter_le ..).trans_eq (card_range 5)
      rw [expand _ le, sum_mul]; apply sum_congr rfl; intro j _; ring
    simp only [term, W, Nat.cast_sum, Nat.cast_mul, sum_mul]; rw [sum_comm]
  let win := fun v => (title v).toNat
  have coeff : ∀ h, legal h → ∀ j : Fin 6, W h win j=W 7 win j ∧ W 7 stop j≤W h stop j ∧
      W h (home h) j≤W 28 (home 28) j := by decide
  have slack : ∀ h, legal h → (h≠7 → W 7 stop 2<W h stop 2) ∧
      (h≠28 → W h (home h) 0<W 28 (home 28) 0) := by decide
  have order (h t : Fin 32) (f g : Fin 32 → ℕ) (le : ∀ j, W h f j≤W t g j) : E h f≤E t g := by
    rw [price, price]; apply div_le_div_of_nonneg_right _ (by positivity); apply sum_le_sum
    intro j _; exact mul_le_mul_of_nonneg_right (by exact_mod_cast le j) (pow_nonneg adv.le _)
  have strict (h t : Fin 32) (f g : Fin 32 → ℕ) (le : ∀ j, W h f j≤W t g j)
      (j : Fin 6) (lt : W h f j<W t g j) : E h f<E t g := by
    rw [price, price]; apply (div_lt_div_iff_of_pos_right (by positivity)).2; apply sum_lt_sum
    · intro i _; exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (pow_nonneg adv.le _)
    · exact ⟨j, mem_univ _, mul_lt_mul_of_pos_right (by exact_mod_cast lt) (pow_pos adv _)⟩
  intro h ok
  have duration j := (coeff h ok j).2.1; have site j := (coeff h ok j).2.2
  refine ⟨?_, order _ _ _ _ duration, ?_, order _ _ _ _ site, ?_⟩
  · change E h win=E 7 win; rw [price, price]; simp_rw [(fun j => (coeff h ok j).1)]
  · constructor
    · intro eq; by_contra ne; exact (strict _ _ _ _ duration 2 ((slack h ok).1 ne)).ne eq
    · rintro rfl; rfl
  · constructor
    · intro eq; by_contra ne; exact (strict _ _ _ _ site 0 ((slack h ok).2 ne)).ne eq
    · rintro rfl; rfl

end MathlibExt.GameTheory.ClinchVenueConflict
