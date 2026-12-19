/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Concentration charges on oracle effort

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average. The allocation here
also charges for concentrating too much sampling probability on one stratum.
-/

@[expose] public section
namespace MathlibExt.Probability.PeakPricedOracleAllocation
open Finset

/-- **Variance bill plus a charge on the largest single effort.**
Sum squared stratum loads divided by the efforts, then add the price times
the supplied peak effort. A comparison may use an upper bound on the peak;
for positive prices the smallest such bound costs least. Efforts below are
in common units with a fixed total, not necessarily total one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle average by queries.
Charging a concentrating design for its largest stratum effort changes the allocation objective.
-/
noncomputable def bill {I : Type*} [Fintype I] (a w : I → ℝ) (price peak : ℝ) :=
  (∑ i,(a i)^2/w i)+price*peak

/-- **The excess squared loads price a uniquely optimal clipped allocation.**
On a finite nonempty roster take positive loads, a positive threshold $L$,
and a named load at least $L$. Give each stratum the smaller of its load and
$L$, and fix total effort at the sum of these amounts. Charge one unit of
peak price for each unit of excess of the squared load-to-effort ratio over
one, summed across strata. This nonnegative price makes the clipped design
uniquely optimal among positive allocations of that total. The statement
also gives an exact decomposition of every rival's excess cost into squares
and unused headroom on the charged strata. The optimum is uniform exactly
when every load reaches the threshold, including equality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan motivates estimating an average by sampling.
The result here prices concentration jointly with the inverse-effort variance bill. -/
theorem optimum {I : Type*} [Fintype I] (a : I → ℝ) (L : ℝ) (o : I)
    (pos : ∀ i, 0 < a i) (pL : 0 < L) (hit : L ≤ a o) :
    let x := fun i ↦ min (a i) L; let d := fun i ↦ (a i)^2/(x i)^2-1; let price := ∑ i,d i
    0≤price ∧ ((∀ i,x i=x o) ↔ ∀ i,L≤a i) ∧
      ∀ w : I → ℝ,∀ M : ℝ,(∀ i,0<w i ∧ w i≤M) → (∑ i,w i)=(∑ i,x i) →
        bill a w price M-bill a x price L=
          ∑ i,((a i)^2*(w i-x i)^2/(w i*(x i)^2)+d i*(M-w i)) ∧
        bill a x price L≤bill a w price M ∧ (bill a w price M=bill a x price L → w=x) := by
  intro x d price; have px i : 0<x i := lt_min (pos i) pL
  have dpos i : 0≤d i := by
    dsimp only [d]; apply sub_nonneg.mpr; apply (le_div_iff₀ (sq_pos_of_pos (px i))).mpr
    have h : x i≤a i := min_le_left _ _
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_pos (pos i) (px i)).le]
  have flat i : d i*(L-x i)=0 := by
    by_cases h : a i≤L
    · dsimp [d,x]; rw [min_eq_left h,div_self (sq_pos_of_pos (pos i)).ne']; ring
    · dsimp only [x]; rw [min_eq_right (le_of_not_ge h)]; ring
  have xo : x o=L := min_eq_right hit
  refine ⟨sum_nonneg (fun i _ ↦ dpos i),?_,?_⟩
  · simp only [xo]
    constructor
    · intro h i; rw [←h i]; exact min_le_left _ _
    · exact fun h i ↦ min_eq_right (h i)
  · intro w M hw budget
    let sq := fun i ↦ (a i)^2*(w i-x i)^2/(w i*(x i)^2)
    have cost i : (a i)^2/w i-(a i)^2/x i+d i*(M-L)=sq i+d i*(M-w i)+(x i-w i) := by
      have h : (a i)^2/w i-(a i)^2/x i=sq i+(1+d i)*(x i-w i) := by
        dsimp [sq,d]; field_simp [(px i).ne',(hw i).1.ne']; ring
      linear_combination h-flat i
    have id : bill a w price M-bill a x price L=∑ i,(sq i+d i*(M-w i)) := by
      have h := sum_congr (s₁:=(univ:Finset I)) rfl (fun i _ ↦ cost i)
      simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,budget,sub_self,add_zero] at h
      dsimp [bill,price]; rw [sum_add_distrib]; linear_combination h
    have nn i : 0≤sq i := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (hw i).1
        (sq_pos_of_pos (px i))).le
    have dn i : 0≤d i*(M-w i) := mul_nonneg (dpos i) (sub_nonneg.mpr (hw i).2)
    have all i : 0≤sq i+d i*(M-w i) := add_nonneg (nn i) (dn i)
    refine ⟨id,sub_nonneg.mp (id ▸ sum_nonneg (fun i _ ↦ all i)),?_⟩
    intro eq; rw [eq,sub_self] at id
    have zero := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ all i)).mp id.symm
    funext i; have zz : sq i=0 := by linarith only [zero i (mem_univ i),nn i,dn i]
    have e := (div_eq_zero_iff.mp zz).resolve_right (mul_pos (hw i).1 (sq_pos_of_pos (px i))).ne'
    have z := (mul_eq_zero.mp e).resolve_left (sq_pos_of_pos (pos i)).ne'
    nlinarith only [z,sq_nonneg (w i-x i)]

end MathlibExt.Probability.PeakPricedOracleAllocation
