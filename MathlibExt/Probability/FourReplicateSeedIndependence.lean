/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A sharp replicate count for seedwise independence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, moment calculations, p. 76. Vadhan uses pairwise
independence and computes moments of signed tests. The four-replicate certificate and matching
three-copy counterexample are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FourReplicateSeedIndependence
open Finset

/-- **Three observable terms for a squared conditional independence defect.** At a
fixed seed write $a,b$ for the two bit marginals and $c$ for their joint positive mass.
Use joint positives from two independent replicates, one joint and two marginal positives
from three, or four marginal positives from four. Average over the seed after multiplying.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, moment calculations, p. 76. Vadhan uses pairwise
independence and products of sign measurements. The three shared-seed replicate experiments are
defined here. -/
def terms {I : Type*} [Fintype I] (w a b c : I → ℝ) :=
  (∑ i,w i*(c i)^2,∑ i,w i*c i*a i*b i,∑ i,w i*(a i)^2*(b i)^2)

/-- **Four replicates certify independence at each visible seed; three cannot do so.**
Allow nonnegative masses on finitely many seeds and conditionally independent replicates of a
binary pair. The signed combination of the three readings is zero exactly when every
positive-mass seed has independent bits. For sharpness, one mixture has parameter $t=±1/8$
equally often and the other has $t=0,±1/4$ with weights $3/4,1/8,1/8$. The four-cell law has
marginals $1/2+t,1/2-t$ and joint positive mass $15/64$. All three-copy cell probabilities agree
between mixtures, although the first has zero defect and the second has positive squared defect.
This distinguishes within-seed independence from pooled independence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, pairwise independence, pp. 64–65; §3.6, moment calculations, p. 76. Vadhan analyzes
pairwise independence and low-order moments. The replicate certificate and explicit three-copy
obstruction are proved here. -/
theorem certify {I : Type*} [Fintype I] (w a b c : I → ℝ) (nn : ∀ i, 0 ≤ w i) :
    let R := terms w a b c
    (R.1-2*R.2.1+R.2.2=0 ↔ ∀ i,0 < w i → c i=a i*b i) ∧
      (let cell := fun (t : ℝ) (u v : Bool) ↦
         if u=v then (15:ℝ)/64 else if u then 17/64+t else 17/64-t
       let L := fun f : ℝ → ℝ ↦ (f (1/8)+f (-1/8))/2
       let M := fun f : ℝ → ℝ ↦ 3*f 0/4+(f (1/4)+f (-1/4))/8
       let defect := fun t ↦ (15/64-(1/2+t)*(1/2-t))^2
       (∀ t ∈ ({0,1/8,-1/8,1/4,-1/4} : Finset ℝ),
         (∀ u v,0 ≤ cell t u v) ∧ (∑ u : Bool,∑ v : Bool,cell t u v)=1 ∧
           (cell t true true+cell t true false)=1/2+t ∧ cell t true true+cell t false true=1/2-t) ∧
       (∀ a b c d e f : Bool,L (fun t ↦ cell t a b*cell t c d*cell t e f)=
         M (fun t ↦ cell t a b*cell t c d*cell t e f)) ∧ L defect=0 ∧ 0 < M defect) := by
  classical
  intro R
  have id : R.1-2*R.2.1+R.2.2=∑ i,w i*(c i-a i*b i)^2 := by
    dsimp only [R,terms]; rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  refine ⟨?_,?_⟩
  · rw [id,sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (nn i) (sq_nonneg _))]; constructor
    · intro h i pos; have e := (mul_eq_zero.mp (h i (mem_univ i))).resolve_left pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    · intro h i _; by_cases pos : 0 < w i
      · rw [h i pos]; ring
      · have zero : w i=0 := le_antisymm (le_of_not_gt pos) (nn i); simp [zero]
  · intro cell L M defect
    have affine u v : ∃ x y : ℝ,∀ t,cell t u v=x+y*t := by
      cases u <;> cases v
      · exact ⟨15/64,0,fun _ ↦ by dsimp [cell]; ring⟩
      · exact ⟨17/64,-1,fun _ ↦ by dsimp [cell]; ring⟩
      · exact ⟨17/64,1,fun _ ↦ by dsimp [cell]; ring⟩
      · exact ⟨15/64,0,fun _ ↦ by dsimp [cell]; ring⟩
    refine ⟨?_,?_,by norm_num [L,defect],by norm_num [M,defect]⟩
    · intro t ht; simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,?_,?_,?_⟩ <;>
        first
        | (intro u v; cases u <;> cases v <;> norm_num [cell])
        | norm_num [cell,Fintype.sum_bool]
    · intro u v h k i j; obtain ⟨x,y,e⟩ := affine u v; obtain ⟨z,a,f⟩ := affine h k
      obtain ⟨b,c,g⟩ := affine i j; dsimp [M,L]; simp_rw [e,f,g]; ring

end MathlibExt.Probability.FourReplicateSeedIndependence
