/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Recovering a joint law from two versions of an item-count survey.**
The control arm reports a baseline count from $0$ through $n$. The treatment arm adds one
binary item and reports only the new total. Suppose the two arms share a joint law of the
baseline and extra bit, without assuming independence. The mass at baseline $j$ with bit
one is the control CDF minus the treatment CDF at $j$. Hence the two marginal histograms
identify the whole joint table. They fit such a law exactly when each CDF difference lies
between zero and the control mass at that count. The sum of the differences is the mean
count shift and the prevalence of the extra bit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (estimation of a Bernoulli parameter).
Proved here: the compatibility test and joint-table inverse from two count histograms.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem item_count_joint_recovery (n : ℕ) (p q : ℕ → ℝ)
    (total : (∑ i ∈ range (n + 1), p i) = (∑ i ∈ range (n + 2), q i)) :
    let R := fun j => ∑ i ∈ range (j+1),(p i-q i)
    let fits := fun x : ℕ → ℝ => q 0=p 0-x 0 ∧
      (∀ i < n, q (i+1)=p (i+1)-x (i+1)+x i) ∧ q (n+1)=x n
    (∀ x, fits x ↔ ∀ i ≤ n, x i=R i) ∧
      ((∃ x,fits x ∧ ∀ i ≤ n, x i∈Set.Icc 0 (p i)) ↔ ∀ i ≤ n, R i∈Set.Icc 0 (p i)) ∧
      (∑ i ∈ range (n+1),R i)=(∑ i ∈ range (n+2),(i:ℝ)*q i)-∑ i ∈ range (n+1),(i:ℝ)*p i := by
  intro R fits
  have init : R 0=p 0-q 0 := by simp [R]
  have step i : R (i+1)=R i+(p (i+1)-q (i+1)) := sum_range_succ _ _
  have endp : R n=q (n+1) := by dsimp only [R]; rw [sum_sub_distrib,total,sum_range_succ]; ring
  have inverse x : fits x ↔ ∀ i ≤ n, x i=R i := by
    constructor
    · rintro ⟨z,s,_⟩ i hi; induction i with
      | zero => linarith only [z,init]
      | succ i ih => linarith only [s i (by omega),step i,ih (by omega)]
    · intro h; refine ⟨by rw [h 0 (by omega),init]; ring,?_,by rw [h n le_rfl,endp]⟩
      intro i hi; rw [h _ (by omega),h i hi.le,step]; ring
  refine ⟨inverse,⟨?_,fun h => ⟨R,(inverse R).mpr (fun _ _ => rfl),h⟩⟩,?_⟩
  · rintro ⟨x,f,ok⟩ i hi; rw [←(inverse x).mp f i hi]; exact ok i hi
  · have telescope j : (∑ i ∈ range (j+1),R i)=(j+1:ℝ)*R j-
        (∑ i ∈ range (j+1),(i:ℝ)*(p i-q i)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,sum_range_succ (f:=fun i : ℕ => (i:ℝ)*(p i-q i)),ih,step]
        push_cast; ring
    rw [telescope,endp,sum_range_succ (f:=fun i : ℕ => (i:ℝ)*q i)]
    simp_rw [mul_sub,sum_sub_distrib]; push_cast; ring

end InformationTheory
