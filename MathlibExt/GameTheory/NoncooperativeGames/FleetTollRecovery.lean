/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Reading fleet sizes from two-road toll experiments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FleetTollRecovery
open Finset

/-- **A fleet's routing expense after a unilateral change.** Both roads charge
congestion equal to the total volume they carry, and only road one has a posted
toll $t$. A fleet of size $d$ that originally sent $x$ units to road one considers
sending $z$ there. The old road-one load is $X$, and $D$ is total demand. Both
route loads respond to this fleet's change, even for its vehicles staying put.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
deviations. The two-road bill and divisible routing actions are specified here. -/
def cost (D X t d x z : ℝ) := z * (X - x + z + t) + (d - z) * (D - X + x - z)

-- The successive tolls determine the multiset of positive fleet sizes (the multiplicity of $m$
-- is the count above $m-1$ minus the count above $m$); no declaration here states this.
/-- **Neighbouring toll experiments count the fleets larger than each size.** Finitely many
fleets have nonnegative integer sizes $d_i$, total demand $D=\sum_i d_i$, and send divisible
amounts $x_i\in[0,d_i]$ to road one, with expenses as in `cost`. For every real target
$k\ge 0$ there is exactly one toll $t$ and one equilibrium profile (each $x_i$ minimizes
fleet $i$'s expense over $[0,d_i]$ given the other amounts) for which $t-(D-2\sum_i x_i)=k$,
namely the one in which each fleet sends $\max(0,d_i-k)/2$ to road one. At target zero the
toll is zero and each fleet sends $d_i/2$. For every natural number $j$, the toll at target
$j+1$ exceeds the toll at target $j$ by one plus the number of fleets with $d_i>j$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the deviation
test. The equilibrium experiments and the toll differences are derived here. -/
theorem experiments {I : Type*} [Fintype I] (d : I → ℕ) :
    let D := ∑ i, (d i : ℝ); let flow := fun (k : ℝ) i => max 0 ((d i : ℝ) - k) / 2
    let toll := fun k => k + D - 2*∑ i, flow k i
    let reads := fun (k t : ℝ) (x : I → ℝ) => let X := ∑ i, x i
      t + 2 * X - D=k ∧ ∀ i, x i ∈ Set.Icc 0 (d i : ℝ) ∧ ∀ z ∈ Set.Icc 0 (d i : ℝ),
        cost D X t (d i) (x i) (x i)≤cost D X t (d i) (x i) z
    (∀ k≥0,∀ t x, reads k t x ↔ t=toll k ∧ x=flow k) ∧ toll 0=0 ∧
      (∀ i, flow 0 i=d i / 2) ∧ ∀ j : ℕ, toll (j + 1) - toll j=
        1+∑ i, (if j<d i then (1 : ℝ) else 0) := by
  intro D flow toll reads
  have id (X t k u v z : ℝ) (e : t + 2 * X - D=k) :
      cost D X t u v z - cost D X t u v v=(z - v) * (2 * (z - v) + 2 * v + k - u) := by
    dsimp [cost]; rw [← e]; ring
  have bounds k (kn : 0≤k) i : flow k i ∈ Set.Icc 0 (d i : ℝ) := by
    have pos := Nat.cast_nonneg (α := ℝ) (d i)
    dsimp [flow]; simp only [max_def]; split_ifs <;> constructor <;> linarith
  have zero i : flow 0 i=d i / 2 := by simp [flow]
  refine ⟨?_, ?_, zero, ?_⟩
  · intro k kn t x; constructor
    · rintro ⟨obs, best⟩
      have each i : x i=flow k i := by
        let y := flow k i; let z := (x i + y) / 2; have byy := bounds k kn i
        have bx := (best i).1
        have bz : z ∈ Set.Icc 0 (d i : ℝ) := by
          dsimp [z, y]; constructor <;> linarith [byy.1, byy.2, bx.1, bx.2]
        have hi := (best i).2 z bz; have diff := id _ _ _ (d i) (x i) z obs
        by_contra ne; have strict := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
        change 0<(x i - y) ^ 2 at strict; dsimp only [z] at diff hi
        by_cases large : k≤(d i : ℝ)
        · have sy : y=((d i : ℝ) - k) / 2 := by dsimp [y, flow]; rw [max_eq_right (by linarith)]
          rw [sy] at diff strict hi; nlinarith only [diff, hi, strict]
        · have sy : y=0 := by dsimp [y, flow]; rw [max_eq_left (by linarith)]; ring
          rw [sy] at diff strict hi
          nlinarith only [hi, diff, strict, mul_nonneg bx.1 (show 0≤k - (d i : ℝ) by linarith)]
      have xf := funext each; subst x; exact ⟨by dsimp [toll]; linarith only [obs], rfl⟩
    · rintro ⟨rfl, rfl⟩; have obs : toll k + 2 * (∑ i, flow k i) - D=k := by dsimp [toll]; ring
      refine ⟨obs, ?_⟩; intro i; refine ⟨bounds k kn i, ?_⟩; intro z hz
      have eq := id _ _ _ (d i) (flow k i) z obs
      by_cases large : k≤(d i : ℝ)
      · have v : flow k i=((d i : ℝ) - k) / 2 := by dsimp [flow]; rw [max_eq_right (by linarith)]
        rw [v] at eq ⊢; nlinarith only [eq, sq_nonneg (z - ((d i : ℝ) - k) / 2)]
      · have v : flow k i=0 := by dsimp [flow]; rw [max_eq_left (by linarith)]; ring
        rw [v] at eq ⊢
        nlinarith only [eq, sq_nonneg z, mul_nonneg hz.1 (show 0≤k - (d i : ℝ) by linarith)]
  · dsimp only [toll]; simp_rw [zero]; rw [← sum_div]; dsimp only [D]; ring
  · intro j
    have unit i : 2 * (flow j i - flow (j + 1) i)=if j<d i then (1 : ℝ) else 0 := by
      by_cases lt : j<d i
      · have hi : (j : ℝ) + 1≤d i := by exact_mod_cast (show j + 1≤d i by omega)
        simp only [flow, lt,↓reduceIte, max_eq_right (show 0≤(d i : ℝ) - j by linarith),
          max_eq_right (show 0≤(d i : ℝ) - (j + 1) by linarith)]; ring
      · have hi : (d i : ℝ)≤j := by exact_mod_cast (le_of_not_gt lt)
        simp only [flow, lt,↓reduceIte, max_eq_left (show (d i : ℝ) - j≤0 by linarith),
          max_eq_left (show (d i : ℝ) - (j + 1)≤0 by linarith)]; ring
    have agg := sum_congr (show (univ : Finset I)=univ from rfl) (fun i _ => unit i)
    rw [← mul_sum, sum_sub_distrib] at agg; dsimp only [toll]; linarith only [agg]

end MathlibExt.GameTheory.FleetTollRecovery
