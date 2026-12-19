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

/-! # Inversion regret in a queue with uncertain attendance -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AttendanceQueueRegret
open Finset

/-- **Weighted waiting bill for a queue realization.** Positions are distinct. For each
pair of present customers the earlier one delays the later one by its own service time.
Charge that time at the later customer's waiting rate. Summing these pair contributions
is the total weighted waiting time before service; an absent customer neither incurs nor
imposes a delay. Customer labels provide the enumeration order for unordered pairs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates allocations
by their joint surplus. The realized waiting bill for uncertain attendance is defined here. -/
def bill {I : Type*} [Fintype I] [LinearOrder I] (d w : I → ℝ) (A : Finset I) (r : I → ℕ) :=
  ∑ i,∑ j, if i < j ∧ i ∈ A ∧ j ∈ A then
    (if r i < r j then d i * w j else d j * w i) else 0

/-- **Optimal queues and the exact expected price of inversions.** Label customers in
nondecreasing service-time to waiting-rate order, using the cross-product comparison so
zero rates and ties are allowed. Under an arbitrary finite distribution of attendance
sets, an inversion of labels $i<j$ costs their joint attendance probability times
$d_jw_i-d_iw_j$. The sum over inversions is the excess expected waiting bill over the
ordered baseline. An order is optimal exactly when every inverted pair either never
attends jointly or has equal cross products. No independence of attendance is required;
nonnegative unnormalized scenario weights satisfy the same identity.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, supplies the joint
surplus viewpoint. The random-attendance queue comparison and tie test are proved here. -/
theorem regret {I S : Type*} [Fintype I] [Fintype S] [LinearOrder I] (d w : I → ℝ)
    (smith : ∀ i j, i < j → d i * w j ≤ d j * w i) (A : S → Finset I) (p : S → ℝ)
    (nn : ∀ s, 0 ≤ p s) (base r : I → ℕ) (order : StrictMono base) (inj : Function.Injective r) :
    let W := fun q => ∑ s, p s * bill d w (A s) q
    let pair := fun i j => ∑ s, if i ∈ A s ∧ j ∈ A s then p s else 0
    W r - W base=(∑ i,∑ j, if i < j ∧ r j < r i then pair i j * (d j * w i - d i * w j) else 0) ∧
      W base ≤ W r ∧ (W base=W r ↔
        ∀ i j, i < j → r j < r i → pair i j=0 ∨ d j * w i=d i * w j) := by
  classical
  intro W pair
  let G := fun i j => if i < j ∧ r j < r i then pair i j * (d j * w i - d i * w j) else 0
  let L := fun s i j => if i ∈ A s ∧ j ∈ A s ∧ i < j ∧ r j < r i then
      p s * (d j * w i - d i * w j) else 0
  have localBill s : p s * bill d w (A s) r - p s * bill d w (A s) base=∑ i,∑ j, L s i j := by
    dsimp [bill]; rw [mul_sum, mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [mul_sum, mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro j _
    by_cases h : i < j
    · have b := order h; have ne := inj.ne h.ne
      by_cases x : i ∈ A s <;> by_cases y : j ∈ A s <;> by_cases z : r j < r i <;>
        simp [L, h, b, x, y, z, show (r i < r j) ↔ ¬r j < r i by omega]; ring
    · simp [L, h]
  have sumL i j : (∑ s, L s i j)=G i j := by
    by_cases h : i < j ∧ r j < r i
    · dsimp [L, G, pair]; rw [ite_eq_left h, sum_mul]; apply sum_congr rfl; intro s _
      by_cases a : i ∈ A s <;> by_cases b : j ∈ A s <;> simp [a, b, h.1, h.2]
    · dsimp [L, G]; rw [ite_eq_right h]; apply sum_eq_zero; intro s _; split_ifs <;> grind
  have identity : W r - W base=∑ i,∑ j, G i j := by
    dsimp [W]; rw [← sum_sub_distrib]; simp_rw [localBill]; rw [sum_comm]; apply sum_congr rfl
    intro i _; rw [sum_comm]; exact sum_congr rfl (fun j _ => sumL i j)
  have non i j : 0 ≤ G i j := by
    dsimp [G]; split_ifs with h
    · apply mul_nonneg _ (sub_nonneg.mpr (smith i j h.1)); apply sum_nonneg
      intro s _; split_ifs <;> simp [nn]
    · exact le_rfl
  have row i : 0 ≤ ∑ j, G i j := sum_nonneg (fun j _ => non i j)
  refine ⟨identity, by linarith [sum_nonneg (s := univ) (fun i _ => row i)], ?_⟩
  constructor
  · intro eq i j h z
    have zero : (∑ u,∑ v, G u v)=0 := by linarith
    have iz := (sum_eq_zero_iff_of_nonneg (fun u _ => row u)).1 zero i (mem_univ i)
    have e := (sum_eq_zero_iff_of_nonneg (fun v _ => non i v)).1 iz j (mem_univ j)
    dsimp [G] at e; rw [ite_eq_left ⟨h, z⟩] at e; simpa [sub_eq_zero] using mul_eq_zero.mp e
  · intro all; have zero : (∑ i,∑ j, G i j)=0 := by
      apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _; dsimp [G]; split_ifs with h
      · rcases all i j h.1 h.2 with e|e <;> simp [e]
      · rfl
    linarith

end MathlibExt.GameTheory.AttendanceQueueRegret
