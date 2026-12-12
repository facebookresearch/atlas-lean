/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Maximal lotteries on contests with nested comparison margins -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NestedContestLottery

open Finset

/-- **Margin against a pure alternative.** In a finite pairwise contest $A_{ij}$ is the
signed margin of $i$ against $j$, with $A_{ij}=-A_{ji}$. A lottery $p$ on the alternatives
is maximal if its average margin against every pure alternative is nonnegative. This is
also its security test against arbitrary mixtures of columns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, describes pairwise majority
contests; Theorem 2.3.1, p. 37, gives finite minimax. The lottery margin is defined here. -/
def margin {I : Type*} [Fintype I] (A : I → I → ℝ) (p : I → ℝ) (j : I) := ∑ i, p i * A i j

private theorem cancels {I : Type*} [Fintype I] (A : I → I → ℝ) (p : I → ℝ)
    (skew : ∀ i j, A i j = -A j i) : (∑ j, p j * margin A p j)=0 := by
  let z := fun i j => p i * (p j * A j i)
  have opp (i j) : z i j = -z j i := by dsimp [z]; rw [skew j i]; ring
  have flip : (∑ i,∑ j, z i j) = -(∑ i,∑ j, z i j) := by
    calc _ = ∑ i,∑ j,-z j i := sum_congr rfl fun i _ => sum_congr rfl fun j _ => opp i j
         _ = _ := by simp only [sum_neg_distrib]; rw [sum_comm]
  dsimp [margin]; simp_rw [mul_sum]; change (∑ i,∑ j, z i j)=0; linarith

/-- **Factorization of maximal lotteries in nested contests.** Alternatives have a group
and a label within that group, both from finite sets. Between different groups the margin
depends only on the group pair; inside each group use its own skew-symmetric margin table.
Draw group $i$ with probability $p_i$ and then a label from its conditional law $q_i$.
This lottery is maximal exactly when $p$ is maximal in the group contest and every group
with $p_i>0$ has a maximal conditional lottery. Groups of mass zero impose no restriction
on their conditional law. External and internal margins need not have the same magnitude.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.3.1, p. 37, treats finite zero-sum
games, and §13.5, p. 220, discusses pairwise contests. This factorization is proved here. -/
theorem factor {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (A : I → I → ℝ) (H : I → X → X → ℝ) (p : I → ℝ) (q : I → X → ℝ)
    (skew : ∀ i j, A i j = -A j i) (localSkew : ∀ i x y, H i x y = -H i y x)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ i x, 0 ≤ q i x) (unit : ∀ i, (∑ x, q i x) = 1) :
    let law := fun s : I × X => p s.1 * q s.1 s.2
    let payoff := fun s t : I × X => if s.1=t.1 then H s.1 s.2 t.2 else A s.1 t.1
    (∀ t, 0 ≤ margin payoff law t) ↔ (∀ i, 0 ≤ margin A p i) ∧
      ∀ i, 0 < p i → ∀ y, 0 ≤ margin (H i) (q i) y := by
  classical
  intro law payoff
  have id (j y) : margin payoff law (j, y)=margin A p j + p j * margin (H j) (q j) y := by
    have diag : A j j=0 := by linarith [skew j j]
    have row (i) : (∑ x, law (i, x) * payoff (i, x) (j, y)) =
        p i * A i j + if i=j then p j * margin (H j) (q j) y else 0 := by
      by_cases e : i=j
      · subst i; simp only [law, payoff, ite_true, diag, mul_zero, zero_add, margin, mul_sum];
        apply sum_congr rfl; intro x _; ring
      · simp only [law, payoff, ite_eq_right e, add_zero];
        calc _ = ∑ x, q i x * (p i * A i j) := sum_congr rfl fun _ _ => by ring
             _ = _ := by rw [← sum_mul, unit, one_mul]
    dsimp only [margin]; rw [Fintype.sum_prod_type]
    simp_rw [row]; rw [sum_add_distrib]; simp [margin]
  constructor
  · intro all
    have outerNonneg (j) : 0 ≤ margin A p j := by
      have nn := sum_nonneg (s := univ) fun y _ => mul_nonneg (nq j y) (all (j, y))
      have expand (y) : q j y * margin payoff law (j, y) =
          q j y * margin A p j + p j * (q j y * margin (H j) (q j) y) := by rw [id]; ring
      simp_rw [expand] at nn
      rw [sum_add_distrib,← sum_mul,← mul_sum, unit, cancels _ _ (localSkew j)] at nn; linarith
    have comp := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (np i) (outerNonneg i))).1
      (cancels A p skew)
    refine ⟨outerNonneg, ?_⟩; intro j pos y
    have bind := (mul_eq_zero.mp (comp j (mem_univ _))).resolve_left pos.ne'
    have nonneg := all (j, y); rw [id, bind, zero_add] at nonneg
    exact nonneg_of_mul_nonneg_right nonneg pos
  · rintro ⟨base, local'⟩ ⟨j, y⟩; rw [id]
    rcases (np j).eq_or_lt with z|h
    · rw [← z, zero_mul, add_zero]; exact base j
    · exact add_nonneg (base j) (mul_nonneg h.le (local' j h y))

end MathlibExt.GameTheory.NestedContestLottery
