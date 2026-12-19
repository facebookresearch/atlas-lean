/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Valuing an express pass with random within-class priority -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExpressPassNeutrality
open Finset

/-- **Expected wait before service in two priority classes.** Relative to the customer in
question, let $d_i≥0$ be rival $i$'s service time and $p_i$ its probability of coming
first in the common random order within a class. These pairwise probabilities need not
be independent. If the customer stays regular, every express rival precedes it; if it buys
express service, only express rivals can precede it. The purchase sets are fixed before
the tie-breaking order is drawn.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares actions holding
other choices fixed. The expected waits with an express pass are defined here. -/
def wait {I : Type*} [Fintype I] [DecidableEq I] (d p : I → ℝ) (S : Finset I) (buy : Bool) :=
  ∑ i, d i * (if buy then (if i ∈ S then p i else 0) else (if i ∈ S then 1 else p i))

/-- **Express-pass value and the neutrality test.** As the set of express rivals varies,
the least and greatest expected time savings are the sums of $d_i\min(p_i,1-p_i)$ and
$d_i\max(p_i,1-p_i)$, respectively. Both bounds are attained. The value is independent
of every rival's purchase exactly when each positive-time rival precedes the customer with
probability one half in the common order. In that case buying is weakly optimal exactly
when the fee does not exceed the customer's waiting-cost rate times half the total rival
service time. No tie-breaking decision is prescribed at equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
payoff test. The full range and neutrality criterion for priority purchases are proved here. -/
theorem rangeOfPass {I : Type*} [Fintype I] [DecidableEq I] (d p : I → ℝ) (time : ∀ i, 0 ≤ d i) :
    let V := fun S => wait d p S false - wait d p S true
    let L := ∑ i, d i * min (p i) (1 - p i); let H := ∑ i, d i * max (p i) (1 - p i)
    let fair := ∀ i, 0 < d i → p i=1 / 2
    IsLeast (Set.range V) L ∧ IsGreatest (Set.range V) H ∧ ((∀ S, V S=V ∅) ↔ fair) ∧
      (fair → ∀ (S : Finset I) (w fee : ℝ),
        w * wait d p S true + fee ≤ w * wait d p S false ↔ fee ≤ w * (∑ i, d i) / 2) := by
  intro V L H fair
  have val S : V S=∑ i, d i * (if i ∈ S then 1 - p i else p i) := by
    dsimp [V, wait]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> ring
  let A := univ.filter fun i => 1 - p i ≤ p i
  let B := univ.filter fun i => p i ≤ 1 - p i
  have lo : V A=L := by
    rw [val]; apply sum_congr rfl; intro i _; congr 1
    simp only [A, mem_filter, mem_univ, true_and]; split_ifs with le
    · exact (min_eq_right le).symm
    · exact (min_eq_left (le_of_not_ge le)).symm
  have hi : V B=H := by rw [val]; apply sum_congr rfl; intro i _; simp [B, max_def]
  have bounds S : L ≤ V S ∧ V S ≤ H := by
    rw [val]; constructor <;> apply sum_le_sum <;> intro i _ <;>
      apply mul_le_mul_of_nonneg_left _ (time i) <;> split_ifs <;> grind
  have same (ok : fair) S : V S=(∑ i, d i) / 2 := by
    rw [val, sum_div]; apply sum_congr rfl; intro i _
    rcases (time i).eq_or_lt with z|z
    · simp [← z]
    · rw [ok i z]; split_ifs <;> ring
  refine ⟨⟨⟨A, lo⟩, by rintro _ ⟨S, rfl⟩; exact (bounds S).1⟩,
    ⟨⟨B, hi⟩, by rintro _ ⟨S, rfl⟩; exact (bounds S).2⟩,
    ⟨?_, fun f S => (same f S).trans (same f ∅).symm⟩, ?_⟩
  · intro const i di; have eq : L=H := lo.symm.trans ((const A).trans ((const B).symm.trans hi))
    have ei := (sum_eq_sum_iff_of_le (fun j (_ : j ∈ univ) =>
      mul_le_mul_of_nonneg_left (min_le_max (a := p j) (b := 1 - p j)) (time j))).1 eq i
        (mem_univ i)
    have h := mul_left_cancel₀ di.ne' ei
    change min (p i) (1 - p i)=max (p i) (1 - p i) at h
    rcases le_total (p i) (1 - p i) with a|a
    · rw [min_eq_left a, max_eq_right a] at h; linarith
    · rw [min_eq_right a, max_eq_left a] at h; linarith
  · intro ok S w fee; have e := same ok S; dsimp [V] at e
    constructor <;> intro h <;> linarith only [h, congrArg (w*·) e]

end MathlibExt.GameTheory.ExpressPassNeutrality
