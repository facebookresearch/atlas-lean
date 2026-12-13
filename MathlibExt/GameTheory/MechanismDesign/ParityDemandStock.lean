/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Minimax inventory regret under observationally identical two-store demand data -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ParityDemandStock

/-- **Profit on an advance inventory order shared among three stores.** Unit retail
value is one and inventory costs $c$ per unit. A single stockpile can satisfy demand
at any store; leftover stock has no value. Four equally likely demand totals are given
by $v$. No information about the realized demand arrives before committing the order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, compares a chosen
action to a hindsight benchmark. The inventory payoff and demand experiments are defined here. -/
def profit (c : ℝ) (v : Fin 4 → ℕ) (q : Fin 4) : ℝ :=
  ((min q.val (v 0) + min q.val (v 1) + min q.val (v 2) + min q.val (v 3) : ℕ) : ℝ) / 4 - c * q.val

/-- **Pairwise-identical demand can require a strictly mixed robust stocking decision.**
Compare uniform demand on even and odd three-bit words. In either environment every
pair of store reports is a fair independent pair. For $1/4<c<3/4$ the best order is two
units in the even environment and one in the odd. A decision maker assessed by its
larger expected profit shortfall, relative to the best fixed order in each environment,
uniquely minimizes it by mixing those orders, buying two with chance $3/2-2c$. Both
regrets are then equal. Orders of zero and three receive no mass, and neither pure
one-unit nor pure two-unit purchasing can attain the same worst regret.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, describes regret
against a fixed action. The dependence ambiguity and optimal hedge are proved here. -/
theorem hedge (c : ℝ) (cost : c ∈ Set.Ioo (1 / 4) (3 / 4)) :
    let E := profit c ![0, 2, 2, 2]; let O := profit c ![1, 1, 1, 3]
    let mean := fun (w f : Fin 4 → ℝ) => w 0 * f 0 + w 1 * f 1 + w 2 * f 2 + w 3 * f 3
    let regret := fun w => max (E 2 - mean w E) (O 1 - mean w O)
    let z := 3 / 2 - 2 * c; let V := z * (c - 1 / 4); let W : Fin 4 → ℝ := ![0, 1 - z, z, 0]
    (∀ q, q≠2 → E q<E 2) ∧ (∀ q, q≠1 → O q<O 1) ∧ z ∈ Set.Ioo 0 1 ∧
      E 2 - mean W E=V ∧ O 1 - mean W O=V ∧
      ∀ w : Fin 4 → ℝ, (∀ i, 0≤w i) → w 0 + w 1 + w 2 + w 3=1 →
        V≤regret w ∧ (regret w=V ↔ w=W) := by
  intro E O mean regret z V W
  have pos : 0<z := by dsimp [z]; linarith only [cost.2]
  have small : z<1 := by dsimp [z]; linarith only [cost.1]
  have A := sub_pos.mpr cost.2; have B := sub_pos.mpr cost.1
  have tie : (1 - z) * (3 / 4 - c)=V := by dsimp [z, V]; ring
  have es : E 2 - mean W E=V := by dsimp [E, profit, mean, W, z, V]; norm_num; ring
  have os : O 1 - mean W O=V := by dsimp [O, profit, mean, W, z, V]; norm_num; ring
  refine ⟨?_, ?_,⟨pos, small⟩, es, os, ?_⟩
  · intro q ne; fin_cases q <;> first | exact (ne rfl).elim | norm_num [E, profit]; linarith
  · intro q ne; fin_cases q <;> first | exact (ne rfl).elim | norm_num [O, profit]; linarith
  · intro w nn mass; let t := w 2 + w 3
    have e : E 2 - mean w E=(1 - t) * (3 / 4 - c) + w 0 * (3 / 4 - c) + w 3 * c := by
      dsimp [E, mean, profit, t]; norm_num; linear_combination (c - 3 / 4) * mass
    have o : O 1 - mean w O=t * (c - 1 / 4) + w 0 * (1 - c) + w 3 * (c - 1 / 4) := by
      dsimp [O, mean, profit, t]; norm_num; linear_combination (c - 1) * mass
    have errE := add_nonneg (mul_nonneg (nn 0) A.le) (mul_nonneg (nn 3) (by linarith only [cost.1]))
    have errO := add_nonneg (mul_nonneg (nn 0) (by linarith only [cost.2] : 0≤1 - c))
      (mul_nonneg (nn 3) B.le)
    have low (lt : t<z) : V<regret w := by
      apply lt_of_lt_of_le _ (le_max_left ..)
      nlinarith only [e, tie, errE, mul_pos (sub_pos.mpr lt) A]
    have high (lt : z<t) : V<regret w := by
      apply lt_of_lt_of_le _ (le_max_right ..); dsimp [V]
      nlinarith only [o, errO, mul_pos (sub_pos.mpr lt) B]
    have eql (eq : t=z) : V≤regret w := by
      apply le_trans _ (le_max_left ..); rw [e, eq, tie]; linarith only [errE]
    refine ⟨(lt_trichotomy t z).elim (fun l => (low l).le)
      (fun v => v.elim eql (fun l => (high l).le)), ?_⟩
    constructor
    · intro bound; have eq : t=z := by
        rcases lt_trichotomy t z with l|e'|l <;> first | assumption | linarith only [low l, bound] |
          linarith only [high l, bound]
      have inc := le_max_left (E 2 - mean w E) (O 1 - mean w O); change _ ≤ regret w at inc
      rw [e, eq, tie, bound] at inc
      have ec : 0<c := by linarith only [cost.1]
      have zeros := (add_eq_zero_iff_of_nonneg (mul_nonneg (nn 0) A.le) (mul_nonneg (nn 3) ec.le)).1
        (show w 0 * (3 / 4 - c) + w 3 * c=0 by linarith only [inc, errE])
      have a := (mul_eq_zero.mp zeros.1).resolve_right A.ne'
      have b := (mul_eq_zero.mp zeros.2).resolve_right ec.ne'
      dsimp [t] at eq; funext i; fin_cases i <;> dsimp [W] <;> linarith only [mass, eq, a, b]
    · rintro rfl; dsimp only [regret]; rw [es, os, max_self]

end MathlibExt.GameTheory.ParityDemandStock
