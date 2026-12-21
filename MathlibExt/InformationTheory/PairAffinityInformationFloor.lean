/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.InformationTheory.LogSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma infoJensen {T : Type*} [Fintype T] (p f : T → ℝ) (pp : ∀ i, 0 < p i)
      (pn : ∑ i, p i = 1) (fp : ∀ i, 0 < f i) : (∑ i, p i*log (f i)) ≤ log (∑ i, p i*f i) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun i (_ : i ∈ univ) => (pp i).le) pn (fun i _ => (fp i : f i ∈ Set.Ioi 0))

/-- **Pairwise power affinities give a lower bound on information in a mixture.**
Let a finite label have positive probabilities $w_i$, and let its observation have positive
conditional laws $q_i$ on a nonempty finite alphabet. For $0\le t\le 1$ form the overlap
$A_{ij}=\sum_y q_i(y)^t q_j(y)^{1-t}$. Mutual information in nats is at least
$-\sum_i w_i\log(\sum_j w_j A_{ij})$. This logarithmic average is in turn bounded from below
by the negative logarithm of the single overall mean overlap. The bounds include both endpoints.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercises I.57(b) and I.58, p. 188, ask for lower bounds involving
pairwise Rényi distances. The finite positive-law formulation in nats using power affinities
and the endpoint conventions is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pair_affinity_information_floor {I Y : Type*} [Fintype I] [Nonempty I]
    [Fintype Y] [Nonempty Y] (w : I → ℝ) (q : I → Y → ℝ) (hw : ∀ i, 0 < w i)
    (wn : ∑ i, w i = 1) (hq : ∀ i y, 0 < q i y) (qn : ∀ i, ∑ y, q i y = 1) :
    let m := fun y => ∑ i, w i * q i y
    let info := ∑ i, w i * ∑ y, q i y * log (q i y / m y)
    let A := fun (t : ℝ) i j => ∑ y, q i y ^ t * q j y ^ (1-t)
    let Z := fun t i => ∑ j, w j * A t i j
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      -log (∑ i, w i * Z t i) ≤ -∑ i, w i * log (Z t i) ∧ -∑ i, w i * log (Z t i) ≤ info) ∧
      (∀ i, Z 0 i = 1) ∧ ∀ i, Z 1 i = 1 := by
  intro m info A Z
  have mp y : 0 < m y := sum_pos (fun i _ => mul_pos (hw i) (hq i y)) univ_nonempty
  refine ⟨?_,?_,?_⟩
  · intro t _
    let R := fun i y => q i y ^ (1-t)
    let s := fun y => ∑ i,w i*R i y
    have rp i y : 0 < R i y := rpow_pos_of_pos (hq i y) _
    have sp y : 0 < s y := sum_pos (fun i _ => mul_pos (hw i) (rp i y)) univ_nonempty
    have zp i : 0 < Z t i := sum_pos (fun j _ => mul_pos (hw j)
      (sum_pos (fun y _ => mul_pos (rpow_pos_of_pos (hq i y) t) (rp j y)) univ_nonempty))
      univ_nonempty
    refine ⟨neg_le_neg (infoJensen w (Z t) hw wn zp),?_⟩
    have row i : -log (Z t i) ≤ ∑ y,q i y*log (R i y/s y) := by
      have j := infoJensen (q i) (fun y => s y/R i y) (hq i) (qn i)
        (fun y => div_pos (sp y) (rp i y))
      have split y : q i y*(s y/R i y)=∑ j,w j*(q i y^t*R j y) := by
        have e : q i y/R i y = q i y^t := by
          rw [show R i y=q i y^(1-t) from rfl,Real.rpow_sub (hq i y),Real.rpow_one]
          field_simp [(hq i y).ne',(rpow_pos_of_pos (hq i y) t).ne']
        rw [mul_div_left_comm,e];dsimp only [s];rw [sum_mul];apply sum_congr rfl;intros;ring
      have total : (∑ y,q i y*(s y/R i y))=Z t i := by
        simp_rw [split];rw [sum_comm];simp_rw [← mul_sum];rfl
      rw [total] at j
      have neg y : q i y*log (s y/R i y) = -(q i y*log (R i y/s y)) := by
        rw [log_div (sp y).ne' (rp i y).ne',log_div (rp i y).ne' (sp y).ne'];ring
      simp_rw [neg,sum_neg_distrib] at j;linarith
    have col y : (∑ i,w i*q i y*log (R i y/s y)) ≤ ∑ i,w i*q i y*log (q i y/m y) := by
      let U := fun i => w i*q i y
      let V := fun i => w i*R i y*(m y/s y)
      have vn : ∑ i,V i=m y := by
        dsimp only [V];rw [← sum_mul];change s y*(m y/s y)=_;field_simp [(sp y).ne']
      have l := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ U V
        (fun i _ => (mul_pos (hw i) (hq i y)).le)
        (fun i _ => mul_pos (mul_pos (hw i) (rp i y)) (div_pos (mp y) (sp y)))
      rw [vn,show ∑ i,U i=m y from rfl,div_self (mp y).ne',log_one,mul_zero] at l
      have term i : U i*log (U i/V i) = w i*q i y*log (q i y/m y)-w i*q i y*log (R i y/s y) := by
        have e : U i/V i = (q i y/m y)/(R i y/s y) := by
          dsimp [U,V];field_simp [(hw i).ne',(sp y).ne',(rp i y).ne',(mp y).ne']
        rw [e,log_div (div_pos (hq i y) (mp y)).ne' (div_pos (rp i y) (sp y)).ne'];dsimp [U];ring
      simp_rw [term,sum_sub_distrib] at l;linarith
    have l := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (row i) (hw i).le
    simp_rw [mul_neg,sum_neg_distrib,mul_sum,← mul_assoc] at l
    apply l.trans;dsimp only [info];simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i y => w i*q i y*log (q i y/m y))]
    exact sum_le_sum fun y _ => col y
  · intro i;dsimp [Z,A];simp [qn,wn]
  · intro i;dsimp [Z,A];simp [qn,wn]

end InformationTheory
