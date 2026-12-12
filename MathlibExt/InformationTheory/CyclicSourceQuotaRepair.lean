/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-!
# Least adjustment for cyclic source quotas

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes sources uniform on finite supports. The overlapping
cyclic quota constraints and optimal integer adjustment are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicSourceQuotaRepair
open Finset

/-- **Cumulative imbalance between the two kinds of adjacent-pair quota.** Within
pair $i$ the prescribed number of ones is $s_i$; the second block and the next first
block together require $t_i$. The cumulative discrepancy is zero before the first pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers flat supports. This recurrence for cyclic pairs of
supports is defined here. -/
def drift (s t : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => drift s t i + (t i-s i)

/-- **Cyclic quota feasibility and optimal squared repair have a one-parameter test.**
Consider a ring of $n$ block pairs with integral capacities $c_i,d_i$. The positive
counts $X_i,Y_i$ lie between zero and their capacities. The prescribed adjacent sums
alternate between $s_i,t_i$. The first-block counts are uniquely fixed by their initial
value; the last boundary closes precisely at zero total discrepancy. Among feasible
initial values, an integer minimizes the sum of squared changes from given first- and
second-block reference counts exactly when neither feasible adjacent integer improves
it. The empty ring also obeys these equivalences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes uniform sources on finite supports. The cyclic
output-quota and repair criterion for their block unions is derived here. -/
theorem repair (n : ℕ) (s t c d r v : ℕ → ℤ) :
    let X := fun z i ↦ z+drift s t i
    let Y := fun z i ↦ s i-X z i
    let ok := fun z ↦ ∀ i<n, 0≤X z i ∧ X z i≤c i ∧ 0≤Y z i ∧ Y z i≤d i
    let cost := fun z ↦ ∑ i ∈ range n, ((X z i-r i)^2+(Y z i-v i)^2)
    (∀ z, (∃ x y : ℕ → ℤ,x 0=z ∧ x n=z ∧ ∀ i<n,
      0≤x i ∧ x i≤c i ∧ 0≤y i ∧ y i≤d i ∧ x i+y i=s i ∧ y i+x (i+1)=t i) ↔
      drift s t n=0 ∧ ok z) ∧
    ∀ z, ok z → ((∀ k,ok k → cost z≤cost k) ↔
      (ok (z-1) → cost z≤cost (z-1)) ∧ (ok (z+1) → cost z≤cost (z+1))) := by
  intro X Y ok cost
  constructor
  · intro z; constructor
    · rintro ⟨x,y,start,last,fit⟩
      have path i (hi : i≤n) : x i=X z i := by
        induction i with
        | zero => simpa [X,drift] using start
        | succ i ih =>
          obtain ⟨_,_,_,_,a,b⟩ := fit i (by omega); have e := ih (by omega)
          dsimp only [X,drift] at *; omega
      refine ⟨by have e := path n le_rfl; dsimp only [X] at e; omega,?_⟩; intro i hi
      obtain ⟨a,b,e,f,g,_⟩ := fit i hi; have xt := path i hi.le; dsimp only [Y]; omega
    · rintro ⟨close,good⟩; refine ⟨X z,Y z,by simp [X,drift],by simp [X,close],?_⟩
      intro i hi; obtain ⟨a,b,h,k⟩ := good i hi
      refine ⟨a,b,h,k,?_,?_⟩ <;> dsimp [X,Y,drift] <;> ring
  · intro z good; constructor
    · intro all; exact ⟨all _,all _⟩
    · rintro ⟨le,ri⟩ k feasible
      let G := ∑ i ∈ range n,2*((X z i-r i)-(Y z i-v i))
      have delta (h : ℤ) : cost (z+h)-cost z=h*G+2*n*h^2 := by
        dsimp only [cost,G]; rw [← sum_sub_distrib]; rw [mul_sum];
        have e : ∀ i : ℕ,(X (z+h) i-r i)^2+(Y (z+h) i-v i)^2-
            ((X z i-r i)^2+(Y z i-v i)^2)=h*(2*((X z i-r i)-(Y z i-v i)))+2*h^2 := by
          intro i; dsimp [X,Y]; ring
        simp only [e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]; ring
      have between j (a : min z k ≤ j) (b : j ≤ max z k) : ok j := by
        intro i hi; have A := good i hi; have B := feasible i hi
        dsimp only [X,Y] at *; rcases le_total z k with h|h
        · rw [min_eq_left h] at a; rw [max_eq_right h] at b; omega
        · rw [min_eq_right h] at a; rw [max_eq_left h] at b; omega
      rcases lt_trichotomy k z with left|rfl|right
      · have near := le (between (z-1) (by omega) (by omega)); have atOne := delta (-1)
        have all := delta (k-z); rw [show z+(k-z)=k by ring] at all
        have sign : 0 ≤ ((k-z)^2+(k-z)) := by
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k-z≤0 by omega) (show k-z+1≤0 by omega)]
        have bd : G ≤ 2*n := by rw [show z+(-1)=z-1 by ring] at atOne; linarith
        nlinarith only [all,mul_nonneg (sub_nonneg.mpr bd) (show 0≤z-k by omega),
          mul_nonneg (show 0≤2*(n:ℤ) by positivity) sign]
      · rfl
      · have near := ri (between (z+1) (by omega) (by omega)); have atOne := delta 1
        have all := delta (k-z); rw [show z+(k-z)=k by ring] at all
        have sign : 0 ≤ ((k-z)^2-(k-z)) := by
          nlinarith [mul_nonneg (show 0≤k-z by omega) (show 0≤k-z-1 by omega)]
        have bd : 0 ≤ G+2*n := by linarith
        nlinarith only [all,mul_nonneg bd (show 0≤k-z by omega),
          mul_nonneg (show 0≤2*(n:ℤ) by positivity) sign]

end MathlibExt.InformationTheory.CyclicSourceQuotaRepair
