/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A least-square, budget-balanced transfer supporting mixed play -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BalancedMixedImplementation

open Finset

/-- **Mean under a target mixed profile.** Row $i$ and column $j$ are selected independently
with probabilities $p_i$ and $q_j$. The weighted mean of a cell table is its expectation
under that product law. A transfer in a cell is added to the row player's payoff and
subtracted from the column player's, so it is budget balanced in every realized outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, compares payoffs under
mixed strategies. The target-profile transfer normalization is defined here. -/
def mean {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ) (t : I → J → ℝ) :=
  ∑ i, p i * (∑ j, q j * t i j)

private theorem swap {I J : Type*} [Fintype I] [Fintype J] (p : I → ℝ) (q : J → ℝ)
    (t : I → J → ℝ) : mean p q t=∑ j, q j * (∑ i, p i * t i j) := by
  dsimp [mean]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _; ring

/-- **Unique least-square implementation by a balanced transfer.** At a fully supported
finite product distribution, let $a_i$ be the row player's expected payoff for row $i$
and $b_j$ the column player's for column $j$. Write $A,B$ for their respective means.
The unique transfer with smallest expected square among zero-mean transfers making this
profile a Nash equilibrium is $T_{ij}=A-a_i+b_j-B$. Any other feasible table is $T+D$,
where $D$ averages to zero in each row and column. Its expected squared size exceeds that
of $T$ by exactly the expected square of $D$. Indifference across all rows and all columns
is the equilibrium test here because the target plays every action with positive mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.2.1, p. 77, tests mixed Nash play.
The zero-mean implementation and squared-transfer identity are proved here. -/
theorem least {I J : Type*} [Fintype I] [Fintype J] (p a : I → ℝ) (q b : J → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ j, 0 < q j) (P : (∑ i, p i) = 1) (Q : (∑ j, q j) = 1) :
    let A := ∑ i, p i * a i; let B := ∑ j, q j * b j
    let row := fun (t : I → J → ℝ) i => ∑ j, q j * t i j
    let col := fun (t : I → J → ℝ) j => ∑ i, p i * t i j
    let fit := fun t => mean p q t=0 ∧ ∃ x y : ℝ,
      (∀ i, a i + row t i=x) ∧ ∀ j, b j - col t j=y
    let T := fun i j => A - a i + (b j - B); let cost := fun t => mean p q (fun i j => (t i j) ^ 2)
    fit T ∧ ∀ t, (fit t ↔ (∀ i, row t i=A - a i) ∧ ∀ j, col t j=b j - B) ∧
      (fit t → cost t=cost T + cost (fun i j => t i j - T i j) ∧ (cost t=cost T ↔ t=T)) := by
  intro A B row col fit T cost
  have rows i : row T i=A - a i := by
    dsimp [row, T]; simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,← sum_mul, Q];
    dsimp [B]; ring
  have cols j : col T j=b j - B := by
    dsimp [col, T]; simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,← sum_mul, P];
    dsimp [A]; ring
  have norm (t) : fit t ↔ (∀ i, row t i=A - a i) ∧ ∀ j, col t j=b j - B := by
    constructor
    · rintro ⟨zero, x, y, h, k⟩; change (∑ i, p i * row t i)=0 at zero
      have ea : (∑ i, p i * (a i + row t i))=x := by simp_rw [h,← sum_mul, P, one_mul]
      have eb : (∑ j, q j * (b j - col t j))=y := by simp_rw [k,← sum_mul, Q, one_mul]
      simp_rw [mul_add, sum_add_distrib, zero, add_zero] at ea
      have colzero : (∑ j, q j * col t j)=0 := (swap p q t).symm.trans zero
      simp_rw [mul_sub, sum_sub_distrib, colzero, sub_zero] at eb
      change A=x at ea; change B=y at eb
      exact ⟨fun i => by linarith [h i], fun j => by linarith [k j]⟩
    · rintro ⟨x, y⟩; refine ⟨?_, A, B, fun i => by rw [x]; ring, fun j => by rw [y]; ring⟩
      change (∑ i, p i * row t i)=0
      simp_rw [x, mul_sub, sum_sub_distrib,← sum_mul, P, one_mul]; exact sub_self _
  refine ⟨(norm T).2 ⟨rows, cols⟩, ?_⟩; intro t; refine ⟨norm t, ?_⟩; intro ok
  let D := fun i j => t i j - T i j
  obtain ⟨r, c⟩ := (norm t).1 ok
  have zr i : (∑ j, q j * D i j)=0 := by
    dsimp [D]; simp_rw [mul_sub, sum_sub_distrib]
    change row t i - row T i=0; rw [r, rows, sub_self]
  have zc j : (∑ i, p i * D i j)=0 := by
    dsimp [D]; simp_rw [mul_sub, sum_sub_distrib]
    change col t j - col T j=0; rw [c, cols, sub_self]
  have cross : mean p q (fun i j => T i j * D i j)=0 := by
    have one i j : q j * (T i j * D i j)=
        (A - a i) * (q j * D i j) + (q j * (b j - B)) * D i j := by dsimp [T]; ring
    dsimp [mean]; simp_rw [one, sum_add_distrib,← mul_sum, zr, mul_zero, zero_add, mul_sum]
    rw [sum_comm]; apply sum_eq_zero; intro j _
    have term i : p i * (q j * (b j - B) * D i j)=q j * (b j - B) * (p i * D i j) := by ring
    simp_rw [term,← mul_sum, zc, mul_zero]
  have eq : cost t=cost T + cost D := by
    have one i j : q j * (t i j) ^ 2=q j * (T i j) ^ 2 + q j * (D i j) ^ 2+
        2 * (q j * (T i j * D i j)) := by dsimp [D]; ring
    dsimp only [cost, mean] at cross ⊢
    simp_rw [one, sum_add_distrib,← mul_sum, mul_add];
    have move i : p i * (2 * (∑ j, q j * (T i j * D i j)))=
        2 * (p i * (∑ j, q j * (T i j * D i j))) := by ring
    simp only [move,← mul_sum, cross, mul_zero, add_zero, sum_add_distrib]
  refine ⟨eq,⟨?_, ?_⟩⟩
  · intro tie; have zero : cost D=0 := by linarith
    have inner (i) (j) : 0 ≤ q j * (D i j) ^ 2 := mul_nonneg (pq j).le (sq_nonneg _)
    have non i : 0 ≤ p i * (∑ j, q j * (D i j) ^ 2) :=
      mul_nonneg (pp i).le (sum_nonneg fun j _ => inner i j)
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ => non i)).1 zero
    funext i j; have z := (mul_eq_zero.mp (each i (mem_univ _))).resolve_left (pp i).ne'
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => inner i j)).1 z j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (pq j).ne'))
  · rintro rfl; rfl

end MathlibExt.GameTheory.BalancedMixedImplementation
