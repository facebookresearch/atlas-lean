/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Hidden dispersion in quantity recommendations at a fixed market price -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuantityRecommendationDispersion
open Finset

/-- **Operating profit from a pair of recommended quantities.** A producer supplies
$x$ and its rival supplies $y$, both in the unit interval. The market pays the
linear unit price $3/2-x-y$, and marginal cost is zero. Thus supplying too much
can incur a loss. Profits are evaluated separately in each realized outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
changes of action. The price rule is specified here. -/
def profit (x y : ℝ) := (3 / 2 - x - y) * x

/-- **Immunity to fixed changes in quantity need not make recommendations worth following.**
On a finite distribution of positive-probability outcomes, draw two recommended
quantities in the unit interval. Each producer may ignore its recommendation and
supply a fixed feasible amount. Neither can gain by such a change exactly when
total supply is one in every outcome and each mean is one half. Thus market price
is constant even though individual quantities can vary. On these laws moving
one's own recommendation halfway toward one half is feasible, depends on no
knowledge of the other signal, and gains one quarter of the first producer's
quantity variance. This gain vanishes only for the constant recommendation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
comparisons. The fixed-change and signal-dependent comparisons are derived here. -/
theorem signals {I : Type*} [Fintype I] (p x y : I → ℝ) (pp : ∀ i, 0 < p i)
    (mass : (∑ i, p i) = 1) (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    let avg := fun f : I → ℝ => ∑ i, p i * f i
    let ok := fun a b => ∀ z ∈ Set.Icc (0 : ℝ) 1,
      avg (fun i => profit z (b i))≤avg (fun i => profit (a i) (b i))
    let law := (∀ i, x i + y i=1) ∧ avg x=1 / 2 ∧ avg y=1 / 2
    let choice := fun i => (x i + 1 / 2) / 2
    (ok x y ∧ ok y x ↔ law) ∧ (law →
      (∀ i, choice i ∈ Set.Icc (0 : ℝ) 1) ∧
      avg (fun i => profit (choice i) (y i)) - avg (fun i => profit (x i) (y i))=
        avg (fun i => (x i - 1 / 2) ^ 2) / 4 ∧
      (avg (fun i => (x i - 1 / 2) ^ 2)=0 ↔ ∀ i, x i=1 / 2)) := by
  classical
  intro avg ok law choice
  have fixed z b : avg (fun i => profit z (b i))=profit z (avg b) := by
    have poly i : p i * profit z (b i)=p i * ((3 / 2 - z) * z) - p i * b i * z := by
      dsimp [profit]; ring
    dsimp [avg]; simp_rw [poly]; rw [sum_sub_distrib,← sum_mul,← sum_mul, mass]
    dsimp [profit]; ring
  have eqzero (f : I → ℝ) (nonneg : ∀ i, 0≤f i) (zero : avg f=0) i : f i=0 := by
    have term := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_nonneg (pp j).le (nonneg j))).1 zero i (mem_univ _)
    exact (mul_eq_zero.mp term).resolve_left (pp i).ne'
  have halves (total : ∀ i, x i + y i=1) : avg x + avg y=1 := by
    dsimp [avg]; rw [← sum_add_distrib,← mass]; apply sum_congr rfl; intro i _
    nlinarith only [congrArg (p i*·) (total i)]
  have take (a b : I → ℝ) (total : ∀ i, a i + b i=1) :
      avg (fun i => profit (a i) (b i))=avg a / 2 := by
    dsimp [avg]; rw [sum_div]; apply sum_congr rfl; intro i _; dsimp [profit]
    nlinarith only [congrArg (fun z => p i * a i * z) (total i)]
  have inBox (a : I → ℝ) (inside : ∀ i, a i ∈ Set.Icc 0 1) : avg a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (pp i).le (inside i).1), ?_⟩; rw [← mass]
    apply sum_le_sum; intro i _; nlinarith only [mul_le_mul_of_nonneg_left (inside i).2 (pp i).le]
  constructor
  · constructor
    · rintro ⟨l, r⟩; have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
      have L := l _ half; have R := r _ half
      have sq : avg (fun i => (x i + y i - 1) ^ 2)=avg (fun i => profit (1 / 2) (y i))+
          avg (fun i => profit (1 / 2) (x i)) - avg (fun i => profit (x i) (y i))-
          avg (fun i => profit (y i) (x i)) := by
        dsimp [avg]; rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
        apply sum_congr rfl; intro i _; dsimp [profit]; ring
      have z : avg (fun i => (x i + y i - 1) ^ 2)=0 := le_antisymm (by linarith only [sq, L, R])
        (sum_nonneg (fun i _ => mul_nonneg (pp i).le (sq_nonneg _)))
      have total i : x i + y i=1 := by
        have e := eqzero _ (fun j => sq_nonneg (x j + y j - 1)) z i; nlinarith only [e]
      have s := halves total; have bys := inBox y hy
      let q := (3 / 2 - avg y) / 2
      have gain := l q ⟨by dsimp [q]; linarith [bys.2], by dsimp [q]; linarith [bys.1]⟩
      rw [fixed, take x y total] at gain; dsimp [q, profit] at gain
      have e : avg x=1 / 2 := by
        by_contra ne; rw [show avg y=1 - avg x by linarith only [s]] at gain
        nlinarith only [gain,
          sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      exact ⟨total, e, by linarith only [e, s]⟩
    · rintro ⟨total, mx, my⟩
      have reverse i : y i + x i=1 := by linarith only [total i]
      constructor <;> intro z _
      · rw [fixed, take x y total, mx, my]; dsimp [profit]; nlinarith only [sq_nonneg (z - 1 / 2)]
      · rw [fixed, take y x reverse, mx, my]; dsimp [profit]; nlinarith only [sq_nonneg (z - 1 / 2)]
  · rintro ⟨total, _, _⟩; refine ⟨?_, ?_, ?_⟩
    · intro i; dsimp [choice]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · dsimp only [avg]; rw [← sum_sub_distrib, sum_div]; apply sum_congr rfl; intro i _
      rw [show y i=1 - x i by linarith only [total i]]; dsimp [profit, choice]; ring
    · constructor
      · intro z i; have e := eqzero _ (fun j => sq_nonneg (x j - 1 / 2)) z i; nlinarith only [e]
      · intro e; simp [avg, e]

end MathlibExt.GameTheory.QuantityRecommendationDispersion
