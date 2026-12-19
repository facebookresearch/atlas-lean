/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Complete contour surveys of closed binary trace inventories

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan treats walks through their transition
operators. The threshold for identifying pooled two-state path contrasts is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ClosedTraceContourThreshold
open Finset Polynomial

/-- **Pooled closed binary trace contrast after removing its common stay factor.**
Use paths that start and end at zero and make at least one full excursion. Row $i$
fixes the number of zero stays; column $k$ fixes $k+1$ excursions. For zero- and
one-stay probabilities $s,t$, the normalized response sums $i$th powers of $s/t$
against the row polynomials evaluated at $v=(1-s)(1-t)/t^2$. A common path length
large enough for the whole rectangle is understood: the removed factor is $t^Nv$ at
length $N$. The signed coefficients measure differences of aggregate trace weights,
not probabilities of individual paths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan describes probabilities of paths through
transition products. The closed-trace contour survey is defined here. -/
noncomputable def readout (m : ℕ) (P : ℕ → ℝ[X]) (s t : ℝ) :=
  ∑ i∈range m,(s/t)^i * (P i).eval ((1-s)*(1-t)/t^2)

private theorem grid (x v : ℝ) (px : 0 < x) (pv : 0 < v) :
    ∃ s∈Set.Ioo (0:ℝ) 1,∃ t∈Set.Ioo (0:ℝ) 1,s/t=x ∧ (1-s)*(1-t)/t^2=v := by
  let z := Real.sqrt ((x-1)^2+4*v); have sq : z^2=(x-1)^2+4*v := Real.sq_sqrt (by positivity)
  have non : 0≤z := Real.sqrt_nonneg _
  have wide : |x-1|<z := by nlinarith [sq_abs (x-1),abs_nonneg (x-1)]
  let y := (1+x+z)/2; have yx : x<y := by dsimp [y]; linarith [le_abs_self (x-1)]
  have y1 : 1<y := by dsimp [y]; linarith [neg_le_abs (x-1)]
  have yp : 0<y := by linarith
  refine ⟨x/y,⟨div_pos px yp,(div_lt_one yp).2 yx⟩,1/y,⟨div_pos zero_lt_one yp,(div_lt_one
      yp).2 y1⟩,by field_simp,?_⟩
  field_simp; dsimp [y]; nlinarith only [sq]

private theorem isolate (m : ℕ) (f : ℕ → ℝ) (h : ∀ x : ℝ, 0 < x → (∑ i∈range m,x^i*f i)=0) :
    ∀ i<m,f i=0 := by
  let P := ∑ i∈range m,C (f i)*X^i
  have e : P=0 := by
    apply eq_zero_of_infinite_isRoot; apply (Set.Ioi_infinite (0:ℝ)).mono; intro x hx
    change P.eval x=0; simp only [P,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]
    simpa only [mul_comm] using h x hx
  intro i hi; have v := congrArg (fun q : ℝ[X] ↦ q.coeff i) e
  change (∑ j∈range m,C (f j)*X^j).coeff i=(0:ℝ[X]).coeff i at v
  simpa only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,
    mul_zero,sum_ite_eq,mem_range.mpr hi,ite_true,coeff_zero] using v

/-- **The number of switch-odds contours determines which pooled binary traces remain invisible.**
There are $m+2$ zero-stay rows and excursion counts one through $k+1$. Assume both
marginal inventories have already been audited: a signed change has every row sum zero
and every column sum zero. At each listed positive contour level observe all strictly
interior binary chains with that switch-odds ratio. These readings rule out every
nonzero balanced change exactly when adjoining level one gives more
than $k$ distinct levels. The row totals supply level one for free, but it cannot be counted twice.
When coverage fails the witness moves opposite signed profiles in two different rows,
so even exact knowledge of the entire excursion histogram cannot replace the missing
contour. Small perturbations of a strictly positive table can realize signed changes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan describes transition powers of finite
walks. The completeness threshold for aggregated closed-path inventories is local. -/
theorem threshold (m k : ℕ) (Z : Finset ℝ) (pos : ∀ z ∈ Z, 0 < z) :
    (∀ P : ℕ → ℝ[X], (∀ i<m+2,(P i).natDegree≤k ∧ (P i).eval 1=0) →
      (∑ i∈range (m+2),P i)=0 →
      (∀ s∈Set.Ioo (0:ℝ) 1,∀ t∈Set.Ioo (0:ℝ) 1,(1-s)*(1-t)/t^2∈Z → readout (m+2) P s t=0) →
      ∀ i<m+2,P i=0) ↔ k<(insert 1 Z).card := by
  classical
  let U := insert (1:ℝ) Z
  constructor
  · intro all; by_contra! low
    let F := ∏ z∈U,(X-C z : ℝ[X]); let P := fun i : ℕ ↦ if i=0 then F else if i=1 then -F else 0
    have deg : F.natDegree≤k := (natDegree_prod_le ..).trans (by simpa [natDegree_X_sub_C,U]
        using low)
    have vanish (z) (hz : z∈U) : F.eval z=0 := by
      simp only [F,eval_prod,eval_sub,eval_X,eval_C]
      exact prod_eq_zero hz (sub_self z)
    have bound (i) (_ : i<m+2) : (P i).natDegree≤k ∧ (P i).eval 1=0 := by
      dsimp [P]; split_ifs <;> simp [deg,vanish 1 (mem_insert_self ..)]
    have total : (∑ i∈range (m+2),P i)=0 := by
      have e (i : ℕ) : P i=(if i=0 then F else 0)-(if i=1 then F else 0) := by
        dsimp [P]
        split_ifs <;> simp_all
      simp [e,sum_sub_distrib,show 1<m+2 by omega]
    have hide (s : ℝ) (_ : s∈Set.Ioo (0:ℝ) 1) (t : ℝ) (_ : t∈Set.Ioo (0:ℝ) 1) (h :
        (1-s)*(1-t)/t^2∈Z) : readout (m+2) P s t=0 := by
      dsimp [readout]
      apply sum_eq_zero
      intro i _
      dsimp [P]
      split_ifs <;> simp [vanish _ (mem_insert_of_mem h)]
    have impossible := all P bound total hide 0 (by omega)
    change (if (0:ℕ)=0 then F else _)=0 at impossible
    exact (monic_prod_X_sub_C id U).ne_zero (by simpa [P] using impossible)
  · intro many P rows _ obs i hi
    have zero (z) (hz : z∈Z) : (P i).eval z=0 := by
      apply isolate (m+2) (fun j ↦ (P j).eval z) _ i hi; intro x hx
      obtain ⟨s,hs,t,ht,e,g⟩ := grid x z hx (pos z hz)
      have h := obs s hs t ht (g ▸ hz); simpa only [readout,e,g] using h
    have degree : (P i).natDegree < U.card := (rows i hi).1.trans_lt many
    apply eq_of_degrees_lt_of_eval_finset_eq U (degree_le_natDegree.trans_lt (by
      exact_mod_cast degree)) (by simp)
    intro z h
    rcases mem_insert.mp h with rfl|h
    · simpa using (rows i hi).2
    · simpa using zero z h

end MathlibExt.Probability.ClosedTraceContourThreshold
