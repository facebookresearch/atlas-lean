/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Sharp relative-entropy lower bound at fixed Hellinger affinity.**
For two laws $P,Q$ on a finite nonempty alphabet, with $Q$ positive everywhere, set
$B=\sum_i\sqrt{P_iQ_i}$ and $R_i=\sqrt{P_iQ_i}/B$. Then $D(P\Vert Q)+2\log B=2D(P\Vert R)$.
Consequently $D(P\Vert Q)\ge-2\log B$, with equality exactly when $Q_i=B^2P_i$ on the
support of $P$: the first law is the second conditioned on this support. Every affinity
strictly between zero and one attains the lower bound already on two outcomes. Logarithms
are natural, and zero target masses make zero contributions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, (7.5), p. 117, and §7.6, (7.33), p. 132, give the affinity bound and
its binary sharpness. This formalization proves the exact divergence remainder and characterizes
all equality cases under the stated positivity assumption.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sharp_kl_affinity_gap {X : Type*} [Fintype X] (P Q : X → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 < Q i) (pn : ∑ i, P i = 1) (qn : ∑ i, Q i = 1) :
    let B := ∑ i, √(P i*Q i)
    let R := fun i => √(P i*Q i)/B
    let D := fun q : X → ℝ => ∑ i, P i*log (P i/q i)
    0 < B ∧ B ≤ 1 ∧ D Q+2*log B=2*D R ∧ -2*log B ≤ D Q ∧
      (D Q = -2*log B ↔ ∀ i, 0<P i → Q i=B^2*P i) ∧
      ∀ b ∈ Set.Ioo (0:ℝ) 1, ∃ p q : Bool → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0<q x) ∧
        (∑ x, p x)=1 ∧ (∑ x, q x)=1 ∧ (∑ x, √(p x*q x))=b ∧
        (∑ x, p x*log (p x/q x)) = -2*log b := by
  intro B R D
  have ex : ∃ i, 0<P i := by by_contra! h; have := sum_nonpos (s := univ) fun i _ => h i; linarith
  obtain ⟨j,hj⟩ := ex
  have b0 : 0<B := sum_pos' (fun i _ => sqrt_nonneg _)
    ⟨j,mem_univ _,sqrt_pos_of_pos (mul_pos hj (hq _))⟩
  have b1 : B ≤ 1 := by
    have h := sum_le_sum (s := univ) fun i _ => show √(P i*Q i) ≤ (P i+Q i)/2 by
      rw [sqrt_mul (hp i)]; nlinarith [sq_nonneg (√(P i)-√(Q i)),sq_sqrt (hp i),sq_sqrt (hq i).le]
    rwa [← sum_div,sum_add_distrib,pn,qn,show ((1:ℝ)+1)/2=1 by norm_num] at h
  have r0 i (h : 0<P i) : 0<R i := div_pos (sqrt_pos_of_pos (mul_pos h (hq i))) b0
  have rn : ∑ i, R i=1 := by dsimp only [R]; rw [← sum_div,div_self b0.ne']
  have row i : P i*log (P i/Q i)+P i*(2*log B)=2*(P i*log (P i/R i)) := by
    by_cases z : P i=0
    · simp [z]
    · have pp := lt_of_le_of_ne (hp i) (Ne.symm z)
      rw [log_div z (hq i).ne',log_div z (r0 i pp).ne']; dsimp only [R]
      rw [log_div (sqrt_pos_of_pos (mul_pos pp (hq i))).ne' b0.ne',
        log_sqrt (mul_pos pp (hq i)).le,log_mul z (hq i).ne']; ring
  have gap := sum_congr (s₁ := univ) rfl fun i _ => row i
  rw [sum_add_distrib,← sum_mul,pn,one_mul,← mul_sum] at gap
  have e i : R i*klFun (P i/R i) = P i*log (P i/R i)-P i+R i := by
    by_cases z : P i=0
    · simp [R,z]
    · dsimp [klFun]; field_simp [(r0 i (lt_of_le_of_ne (hp i) (Ne.symm z))).ne']; ring
  have nn i : 0 ≤ R i*klFun (P i/R i) := by
    have h : 0 ≤ R i := div_nonneg (sqrt_nonneg _) b0.le
    exact mul_nonneg h (klFun_nonneg (div_nonneg (hp _) h))
  have id : (∑ i, R i*klFun (P i/R i)) = D R := by
    simp_rw [e,sum_add_distrib,sum_sub_distrib,pn,rn]; dsimp [D]; ring
  have non := sum_nonneg (s := univ) fun i _ => nn i; rw [id] at non
  change D Q+2*log B=2*D R at gap; refine ⟨b0,b1,gap,by linarith,?_,?_⟩
  · constructor
    · intro h i pi; have d0 : D R=0 := by linarith
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp (id.trans d0) i (mem_univ _)
      have ratio := (klFun_eq_zero_iff (div_pos pi (r0 i pi)).le).mp
        ((mul_eq_zero.mp z).resolve_left (r0 i pi).ne')
      have k := (div_eq_one_iff_eq (r0 i pi).ne').mp ratio
      have sq : (P i*B)^2=P i*Q i := by rw [(eq_div_iff b0.ne').mp k,sq_sqrt (mul_pos pi (hq i)).le]
      exact mul_left_cancel₀ pi.ne' (by nlinarith [sq] : P i*Q i = P i*(B^2*P i))
    · intro h; have de : D R=0 := by
        apply sum_eq_zero; intro i _; by_cases z : P i=0
        · simp [z]
        · have pp := lt_of_le_of_ne (hp i) (Ne.symm z)
          have k : R i=P i := by
            dsimp only [R]; rw [h i pp,show P i*(B^2*P i)=(P i*B)^2 by ring,
              sqrt_sq (mul_pos pp b0).le,mul_div_cancel_right₀ _ b0.ne']
          simp [k,z]
      linarith
  · intro b hb
    refine ⟨fun x => if x then 1 else 0,fun x => if x then b^2 else 1-b^2,?_,?_,?_,?_,?_,?_⟩
    · intro x; cases x <;> norm_num
    · intro x; cases x <;> simp only [Bool.false_eq_true,↓reduceIte]
      · nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+b by linarith [hb.1])]
      · exact sq_pos_of_pos hb.1
    · norm_num
    · simp
    · simp [sqrt_sq hb.1.le]
    · simp [log_pow,one_div,log_inv]

end InformationTheory
