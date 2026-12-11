/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set

/-- **Optimizing the quadratic reference recovers total variation exactly.**
Take two laws $p,q$ on a finite alphabet. Among probability weights $r$ positive wherever
$p_i\ne q_i$, minimize $\sum_i(p_i-q_i)^2/r_i$; a zero numerator contributes zero even
when $r_i=0$. The minimum equals four times squared total variation, where total variation
is $\sum_i|p_i-q_i|/2$. For distinct laws the unique minimizer is the normalized absolute
mass discrepancy. If the laws coincide, every feasible reference has cost zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.36, (I.10), pp. 181–182. The display asks for TV as half
the infimum of a square-root quadratic discrepancy over reference measures. The squared
finite-coordinate formula, attainment, and all equality cases including identical laws are
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quadratic_variation_reference {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1) :
    let a := fun i => |p i - q i|
    let Z := ∑ i, a i
    let ok := fun r : X → ℝ => (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = 1 ∧ (∀ i, r i = 0 → p i = q i)
    let cost := fun r : X → ℝ => ∑ i, (p i - q i) ^ 2 / r i
    Z / 2 ≤ 1 ∧ IsLeast {v | ∃ r, ok r ∧ v = cost r} (Z ^ 2) ∧
      ∀ r, ok r → (cost r = Z ^ 2 ↔ ∀ i, a i = Z * r i) := by
  classical
  intro a Z ok cost
  have a0 i : 0≤a i := abs_nonneg _
  have z0 : 0≤Z := sum_nonneg fun i _ => a0 i
  have tv : Z/2 ≤ 1 := by
    have h := sum_le_sum (s := univ) fun i _ => (abs_sub (p i) (q i)).trans_eq
      (by rw [abs_of_nonneg (hp i),abs_of_nonneg (hq i)])
    rw [sum_add_distrib,pn,qn] at h; change _ ≤ _ at h; dsimp [Z,a]; linarith
  have analyze r (hr : ok r) : Z^2 ≤ cost r ∧ (cost r=Z^2 ↔ ∀ i, a i=Z*r i) := by
    let slack := fun i => (a i-Z*r i)^2/r i
    have iden i : slack i=(p i-q i)^2/r i-2*Z*a i+Z^2*r i := by
      by_cases h : r i=0
      · simp [slack,h,a,hr.2.2 i h]
      · dsimp only [slack]; have e : (a i)^2=(p i-q i)^2 := sq_abs _
        field_simp [h]; nlinarith only [congrArg (fun t : ℝ => t) e]
    have total : (∑ i,slack i)=cost r-Z^2 := by
      simp_rw [iden,sum_add_distrib,sum_sub_distrib,← mul_sum,hr.2.1,mul_one]
      change cost r-2*Z*Z+Z^2=_
      ring
    have nn i : 0≤slack i := div_nonneg (sq_nonneg _) (hr.1 i)
    refine ⟨by linarith [sum_nonneg (s := univ) fun i _ => nn i],?_⟩
    constructor
    · intro h i
      have e := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp
        (by rw [total,h,sub_self]) i (mem_univ i)
      by_cases z : r i=0
      · simp [a,z,hr.2.2 i z]
      · change (a i-Z*r i)^2/r i=0 at e
        have sq := (div_eq_zero_iff.mp e).resolve_right z
        nlinarith [sq_nonneg (a i-Z*r i)]
    · intro h; have e : ∑ i,slack i=0 := sum_eq_zero fun i _ => by simp [slack,h i]
      linarith
  have opt : ∃ r, ok r ∧ Z^2=cost r := by
    rcases z0.eq_or_lt with z|z
    · have az i : a i=0 := (sum_eq_zero_iff_of_nonneg (fun i _ => a0 i)).mp z.symm i (mem_univ i)
      have same i : p i=q i := sub_eq_zero.mp (abs_eq_zero.mp (az i))
      have okp : ok p := ⟨hp,pn,fun i _ => same i⟩
      exact ⟨p,okp,((analyze _ okp).2.mpr fun i => by rw [az i,← z,zero_mul]).symm⟩
    · let r := fun i => a i/Z
      have rr : ok r :=
        ⟨fun i => div_nonneg (a0 i) z.le,by dsimp [r]; rw [← sum_div]; exact div_self z.ne',
          fun i h => sub_eq_zero.mp (abs_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right z.ne'))⟩
      exact ⟨r,rr,((analyze r rr).2.mpr fun i => by dsimp [r]; field_simp).symm⟩
  exact ⟨tv,⟨opt,fun _ ⟨r,hr,e⟩ => e ▸ (analyze r hr).1⟩,fun r hr => (analyze r hr).2⟩

end InformationTheory
