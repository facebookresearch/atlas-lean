/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Target inclusion under equal-share service -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TargetUnderwriting
open Finset

/-- **Funding a named group at a given headcount.** There is a nonempty target group with
values $a_i$ and $n$ other possible users with values $b_0≥\cdots≥b_{n-1}$. The service
cost is $F≥0$. At a headcount of all targets plus $k$ outsiders the price is $F/(m+k)$,
where $m$ is the number of targets. Give each targeted user and each of the first $k$
outsiders the positive part of its price shortfall. The bill is their sum; outsiders
beyond $k$ need not receive a subsidy. The entries of $b$ from $n$ onward are unused.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.1 and Exercise 15.b, p. 280,
describe equal-share service. The selective underwriting bill is defined here. -/
def bill {I : Type*} [Fintype I] (a : I → ℝ) (b : ℕ → ℝ) (F : ℝ) (k : ℕ) :=
  let t := F / ((Fintype.card I : ℝ) + k)
  (∑ i, max 0 (t - a i))+∑ j ∈ range k, max 0 (t - b j)

private theorem cheapest (f : ℕ → ℝ) (mono : Monotone f) (S : Finset ℕ) :
    (∑ i ∈ range S.card, f i) ≤ ∑ i ∈ S, f i := by
  let R := range S.card
  have sz : R.card=S.card := card_range _
  have card : (R\S).card=(S\R).card := by
    rw [card_sdiff, card_sdiff, inter_comm R S, sz]
  have lo : (∑ i ∈ R\S, f i) ≤ (R\S).card * f S.card := by
    rw [← nsmul_eq_mul,← sum_const]; apply sum_le_sum; intro i hi
    exact mono (mem_range.mp (mem_sdiff.mp hi).1).le
  have hi : (S\R).card * f S.card ≤ ∑ i ∈ S\R, f i := by
    rw [← nsmul_eq_mul,← sum_const]; apply sum_le_sum; intro i hi
    exact mono (le_of_not_gt fun z => (mem_sdiff.mp hi).2 (mem_range.mpr z))
  rw [card] at lo
  have one := sum_sdiff (s₁ := R ∩ S) (s₂ := R) (f := f) inter_subset_left
  have two := sum_sdiff (s₁ := R ∩ S) (s₂ := S) (f := f) inter_subset_right
  have r : R\(R ∩ S)=R\S := by ext; simp
  have s : S\(R ∩ S)=S\R := by ext; simp
  rw [r] at one; rw [s] at two; change (∑ i ∈ R, f i) ≤ _; linarith

/-- **Sharp subsidy threshold for serving every named user.** Use the rule that serves the
largest affordable equal-share coalition, with acceptance also at equality. The targets
are all served exactly when some affordable coalition contains them. With a nonnegative
sponsor budget $B$, this can be achieved by nonnegative individual top-ups exactly when
$B$ covers the smallest of the $n+1$ headcount bills. The test allows the realized served
group to contain more outsiders than the witness. It includes zero project cost, ties
among outsiders, and an empty outside population.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.6.1 and Exercise 15.b, p. 280, use
a largest affordable set. The targeted funding threshold is proved here. -/
theorem threshold {I : Type*} [Fintype I] [Nonempty I] (a : I → ℝ) (b : ℕ → ℝ) (n : ℕ)
    (sorted : Antitone b) (F B : ℝ) (fee : 0 ≤ F) :
    let price := fun k : ℕ => F / ((Fintype.card I : ℝ) + k)
    let eligible := fun (x : I → ℝ) (y : ℕ → ℝ) => ∃ S ⊆ range n,
      (∀ i, price S.card ≤ a i + x i) ∧ ∀ j ∈ S, price S.card ≤ b j + y j
    let K := range (n + 1)
    let G := K.inf' (by exact nonempty_range_iff.mpr (by omega)) (bill a b F)
    (∀ k : ℕ, 0 ≤ price k ∧ price k * ((Fintype.card I : ℝ) + k)=F) ∧
      ((∃ x y, (∀ i, 0 ≤ x i) ∧ (∀ j ∈ range n, 0 ≤ y j) ∧
      (∑ i, x i) + (∑ j ∈ range n, y j) ≤ B ∧ eligible x y) ↔ G ≤ B) := by
  classical
  intro price eligible K G
  refine ⟨fun k => ⟨div_nonneg fee (by positivity), ?_⟩, ?_⟩
  · dsimp [price]; have pos : 0 < (Fintype.card I : ℝ) + k := by positivity
    field_simp
  constructor
  · rintro ⟨x, y, xn, yn, budget, S, sub, tx, ty⟩
    have kn : S.card ≤ n := (card_le_card sub).trans_eq (card_range _)
    have cheap : Monotone (fun j => max 0 (price S.card - b j)) :=
      fun i j le => max_le_max_left _ (sub_le_sub_left (sorted le) _)
    have tar := sum_le_sum (s := univ)
      (fun i _ => max_le (xn i) (by linarith [tx i] : price S.card - a i ≤ x i))
    have out := sum_le_sum (s := S)
      (fun i hi => max_le (yn i (sub hi)) (by linarith [ty i hi] : price S.card - b i ≤ y i))
    have paid := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => yn i hi)
    have pre := cheapest _ cheap S
    refine (inf'_le (bill a b F) (mem_range.mpr (Nat.lt_succ_of_le kn))).trans ?_
    change (∑ i, max 0 (price S.card - a i)) + (∑ j ∈ range S.card, max 0 (price S.card - b j)) ≤ B
    linarith
  · intro money; obtain ⟨k, hk, eq⟩ := exists_mem_eq_inf' (s := K) (by simp [K]) (bill a b F)
    have kn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    let t := price k; let x := fun i => max 0 (t - a i)
    let y := fun j => if j < k then max 0 (t - b j) else 0
    have sub : range k ⊆ range n := range_mono kn
    have paid : (∑ j ∈ range n, y j)=∑ j ∈ range k, max 0 (t - b j) := by
      dsimp [y]; rw [← sum_filter]; congr 1; ext; simp; omega
    refine ⟨x, y, fun i => le_max_left .., fun j _ => by dsimp [y]; split_ifs <;> simp, ?_,
      range k, sub, ?_, ?_⟩
    · rw [paid]; exact (eq.symm.trans_le money : bill a b F k ≤ B)
    · intro i; rw [card_range]; dsimp [x]; linarith [le_max_right 0 (t - a i)]
    · intro j hj; rw [card_range]; simp only [y, mem_range.mp hj, ite_true]
      linarith [le_max_right 0 (t - b j)]

end MathlibExt.GameTheory.TargetUnderwriting
