/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Blocking-pair count fluctuations in a fixed matching -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BlockingCountMoments
open Finset

/-- **Realized blocking count on a comparison graph.** Select distinct nonmatched pairs
as edges. Each endpoint compares the proposed partner with its fixed current partner. A
pair blocks precisely when both endpoints prefer the proposed partner. With binary
comparison indicators $u_i,v_i$ on the two sides, the number of blocks on the selected
edges is the sum of their products. No randomness in the matching itself is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, defines instability by a pair
with mutual strict preference. The selected-edge block count is defined here. -/
def count {I : Type*} [Fintype I] (u v : I → ℝ) := ∑ i, u i * v i

/-- **Exact variance from pairs of incident edges.** Take independent draws on the two
sides of a fixed matching. On each side assume fair comparisons: the mean of each indicator
is one half, its second moment is one half, distinct comparisons at the same person have
joint moment one third, and comparisons at different people have joint moment one quarter.
These are the local moments of mutually independent uniform strict rankings: two proposed
partners are both preferred exactly when the current partner is last among the three.
If $m$ edges are tested and $D$ counts ordered pairs of distinct edges sharing an endpoint,
the expected number of blocks is $m/4$, and its variance is $(9m+D)/48$. Edges sharing no
endpoint need no correction, including two edges crossing the same two matched couples in
opposite directions. The algebra also applies to real comparison tables with these moments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §10.1, p. 180, supplies the stable-pair criterion.
The comparison-moment count formula is proved here. -/
theorem variance {I A B X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I]
    [DecidableEq A] [DecidableEq B] (a : I → A) (b : I → B)
    (simple : Function.Injective (fun i => (a i, b i))) (p : X → ℝ) (q : Y → ℝ)
    (u : X → I → ℝ) (v : Y → I → ℝ)
    (eu : ∀ i, (∑ x, p x * u x i) = 1 / 2) (ev : ∀ i, (∑ y, q y * v y i) = 1 / 2)
    (pu : ∀ i j,
      (∑ x, p x * (u x i * u x j)) = if i = j then 1 / 2 else
        if a i = a j then 1 / 3 else 1 / 4)
    (pv : ∀ i j,
      (∑ y, q y * (v y i * v y j)) = if i = j then 1 / 2 else
        if b i = b j then 1 / 3 else 1 / 4) :
    let E := fun f : X → Y → ℝ => ∑ x, p x * (∑ y, q y * f x y)
    let Z := fun x y => count (u x) (v y); let m : ℝ := Fintype.card I
    let D := ∑ i,∑ j, if i ≠ j ∧ (a i=a j ∨ b i=b j) then (1 : ℝ) else 0
    E Z=m / 4 ∧ E (fun x y => (Z x y) ^ 2) - (E Z) ^ 2=(9 * m + D) / 48 := by
  classical
  intro E Z m D
  have separate (f : X → ℝ) (g : Y → ℝ) :
      E (fun x y => f x * g y)=(∑ x, p x * f x) * (∑ y, q y * g y) := by
    dsimp [E]; have h x y : q y * (f x * g y)=f x * (q y * g y) := by ring
    simp_rw [h,← mul_sum,← mul_assoc,← sum_mul]
  have lin (f : I → X → Y → ℝ) :
      E (fun x y => ∑ i, f i x y)=∑ i, E (f i) := by
    dsimp [E]
    have line x : (∑ y, q y * (∑ i, f i x y))=∑ i,∑ y, q y * f i x y := by
      simp_rw [mul_sum]; exact sum_comm
    simp_rw [line, mul_sum]; exact sum_comm
  have mean : E Z=m / 4 := by
    change E (fun x y => ∑ i, u x i * v y i)=_; rw [lin (fun i x y => u x i * v y i)]
    simp_rw [separate, eu, ev]; simp [m]; ring
  have square x y : (Z x y) ^ 2=∑ i,∑ j, (u x i * u x j) * (v y i * v y j) := by
    dsimp [Z, count]; rw [pow_two, sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
    apply sum_congr rfl; intro j _; ring
  have pair i j : E (fun x y => (u x i * u x j) * (v y i * v y j)) =
      (3 + (if i=j then 9 else 0) + (if i ≠ j ∧ (a i=a j ∨ b i=b j) then 1 else 0)) / 48 := by
    rw [separate (fun x => u x i * u x j) (fun y => v y i * v y j), pu, pv]
    have inj : a i=a j → b i=b j → i=j := fun e f => simple (Prod.ext e f)
    split_ifs <;> norm_num <;> grind
  refine ⟨mean, ?_⟩; simp_rw [square]; rw [lin]; simp_rw [lin, pair, div_eq_mul_inv,← sum_mul]
  rw [mean]; simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_ite_eq, mem_univ,
    ite_true]; dsimp [D, m]; ring

end MathlibExt.GameTheory.BlockingCountMoments
