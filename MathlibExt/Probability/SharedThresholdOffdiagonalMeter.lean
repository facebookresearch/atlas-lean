/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Anonymous coupling in off-diagonal joint-hit assays

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan analyzes independent randomized repetitions.
Here an unreported shared threshold can correlate two replies; only their joint hit is available.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedThresholdOffdiagonalMeter

/-- **Joint hits from shared or independent uniform thresholds.** Two sites
with rates $x,y$ compare against the same uniform draw with probability $r$,
and against independent draws otherwise. Only the mass of a joint hit is
recorded; neither individual reply is reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan considers independent repetitions. Mixing
shared and independent thresholds and discarding the individual replies are defined here. -/
noncomputable def hit (r x y : ℝ) := r*min x y+(1-r)*x*y

private theorem order (r z : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hz : 0 < z) :
    StrictMono (fun x ↦ hit r x z) := by
  intro a b h; dsimp only [hit]
  have m := mul_le_mul_of_nonneg_left (min_le_min_right z h.le) hr.1
  nlinarith only [m,mul_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr h)) hz]

/-- **Four different rates identify the coupling without a single self-pair.**
Both candidate mixing probabilities lie in $[0,1)$ and all rates in both fits
are strictly between zero and one. Four named sites have strictly increasing
reference rates; no ordering is imposed on the rival. Equal off-diagonal hit
masses fix the mixing probability and the entire rate vector. On three sites
two different strictly interior couplings and rate vectors can match all pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan uses independent trials for error reduction.
Identification without a diagonal or marginal hit and the three-site ambiguity are proved here.
-/
theorem identify {I : Type*} (x X : I → ℝ) (r R : ℝ) (a b c d : I)
    (rates : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ X i ∈ Set.Ioo (0 : ℝ) 1)
    (mix : r ∈ Set.Ico (0 : ℝ) 1 ∧ R ∈ Set.Ico (0 : ℝ) 1)
    (chain : x a < x b ∧ x b < x c ∧ x c < x d) :
    ((∀ i j,i≠j → hit r (x i) (x j)=hit R (X i) (X j)) ↔ r=R ∧ x=X) ∧
      (let u := (![1/10,3/10,1/2] : Fin 3 → ℝ); let U := (![3/25,9/25,131/275] : Fin 3 → ℝ)
       ∀ i j,i≠j → hit (1/2) (u i) (u j)=hit (109/384) (U i) (U j)) := by
  refine ⟨⟨?_,by rintro ⟨rfl,rfl⟩; simp⟩,?_⟩
  · intro obs
    have ab : a≠b := fun h ↦ chain.1.ne (congrArg x h)
    have bc : b≠c := fun h ↦ chain.2.1.ne (congrArg x h)
    have ac : a≠c := fun h ↦ (chain.1.trans chain.2.1).ne (congrArg x h)
    have ranks i j (lt : x i<x j) : X i<X j := by
      obtain ⟨k,ik,jk⟩ : ∃ k,i≠k ∧ j≠k := by
        by_cases ia : i=a <;> by_cases ja : j=a <;> by_cases ib : i=b <;> by_cases jb : j=b
        all_goals first
          | exact ⟨a,by grind,by grind⟩
          | exact ⟨b,by grind,by grind⟩
          | exact ⟨c,by grind,by grind⟩
      have e := order r (x k) mix.1 (rates k).1.1 lt
      change hit r (x i) (x k)<hit r (x j) (x k) at e
      rw [obs i k ik,obs j k jk] at e; exact (order R (X k) mix.2 (rates k).2.1).lt_iff_lt.mp e
    let q := fun i ↦ r+(1-r)*x i; let Q := fun i ↦ R+(1-R)*X i
    have row i j (h : x i<x j) : x i*q j=X i*Q j := by
      have e := obs i j (fun eq ↦ h.ne (congrArg x eq)); dsimp [hit] at e
      rw [min_eq_left h.le,min_eq_left (ranks i j h).le] at e; dsimp [q,Q]; linear_combination e
    have pq i : 0<q i :=
      add_pos_of_nonneg_of_pos mix.1.1 (mul_pos (sub_pos.mpr mix.1.2) (rates i).1.1)
    have pQ i : 0<Q i :=
      add_pos_of_nonneg_of_pos mix.2.1 (mul_pos (sub_pos.mpr mix.2.2) (rates i).2.1)
    let s := q d/Q d; have ps : 0<s := div_pos (pq d) (pQ d)
    have left i (lt : x i<x d) : X i=s*x i := by
      dsimp [s]
      field_simp [(pQ d).ne']
      linear_combination -(row i d lt)
    have base := left a (chain.1.trans (chain.2.1.trans chain.2.2))
    have right i (lt : x a<x i) : s*Q i=q i := by
      have h := row a i lt
      rw [base] at h
      apply mul_left_cancel₀ (rates a).1.1.ne'
      linear_combination -h
    have B := right b chain.1; have C := right c (chain.1.trans chain.2.1)
    dsimp only [Q,q] at B C
    rw [left b (chain.2.1.trans chain.2.2)] at B
    rw [left c chain.2.2] at C
    have slope : s^2*(1-R)=1-r := by
      apply mul_right_cancel₀ (sub_pos.mpr chain.2.1).ne'
      linear_combination C-B
    have off : s*R=r := by linear_combination B-x b*slope
    have z : (s-1)*(s+1-r)=0 := by linear_combination slope+s*off
    have one : s=1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by linarith only [ps,mix.1.2]))
    have equal : R=r := by simpa only [one,one_mul] using off
    refine ⟨equal.symm,funext fun i ↦ ?_⟩; by_cases h : x i<x d
    · simpa only [one,one_mul] using (left i h).symm
    · have t := right i (by linarith only [chain.1,chain.2.1,chain.2.2,le_of_not_gt h])
      dsimp only [Q,q] at t
      rw [one,one_mul,equal] at t
      apply mul_left_cancel₀ (sub_pos.mpr mix.1.2).ne'
      linear_combination -t
  · intro u U i j ne; fin_cases i <;> fin_cases j <;> norm_num [u,U,hit,min_def] at *

end MathlibExt.Probability.SharedThresholdOffdiagonalMeter
