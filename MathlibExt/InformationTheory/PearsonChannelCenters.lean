/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

-- The forward minimum ranges over strictly positive laws: in the source a law with a zero
-- gives infinite forward divergence, while Lean's `x / 0 = 0` would give a finite value.
/-- **The optimal Pearson center depends on which argument is averaged.**
Let a probability vector $w$ weight the rows of a strictly positive finite channel $P$.
For output symbol $y$ put $a_y=\sqrt{\sum_x w_xP_x(y)^2}$ and
$b_y=(\sum_x w_x/P_x(y))^{-1}$. Among strictly positive output laws $q$, the minimum of the
mean $\chi^2(P_x\Vert q)$ equals $(\sum a_y)^2-1$ and is attained by normalizing $a$.
Reversing the arguments, the minimum over all output laws $q$ (nonnegative, summing to one,
zeros allowed) is $1/(\sum b_y)-1$, attained by normalizing $b$. Here Pearson
divergence sums squared mass differences divided by the reference mass. Both alphabets
are finite and nonempty.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.45(a–b), (I.12)–(I.13), p. 184, asks for proofs of the
two Pearson minima and specifies the attaining laws in both directions. This formalization
proves both formulas and verifies the minimizers for strictly positive finite channel rows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pearson_channel_centers {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (w : X → ℝ) (W : X → Y → ℝ) (w0 : ∀ x, 0 ≤ w x) (wn : ∑ x, w x = 1)
    (wp : ∀ x y, 0 < W x y) (row : ∀ x, ∑ y, W x y = 1) :
    let chi := fun p q : Y → ℝ => ∑ y, (p y - q y) ^ 2 / q y
    let a := fun y => √(∑ x, w x * (W x y) ^ 2)
    let b := fun y => (∑ x, w x / W x y)⁻¹
    let A := ∑ y, a y
    let B := ∑ y, b y
    let F := fun q => ∑ x, w x * chi (W x) q
    let G := fun q => ∑ x, w x * chi q (W x)
    IsLeast {r | ∃ q, (∀ y, 0 < q y) ∧ (∑ y, q y) = 1 ∧ r = F q} (A ^ 2 - 1) ∧
      IsLeast {r | ∃ q, (∀ y, 0 ≤ q y) ∧ (∑ y, q y) = 1 ∧ r = G q} (1 / B - 1) ∧
      F (fun y => a y / A) = A ^ 2 - 1 ∧ G (fun y => b y / B) = 1 / B - 1 := by
  intro chi a b A B F G
  obtain ⟨i,hi⟩ : ∃ i, 0<w i := by
    by_contra! h
    have := sum_nonpos (s := univ) fun j _ => h j
    linarith
  have asq y : (a y)^2 = ∑ x, w x*(W x y)^2 :=
    sq_sqrt (sum_nonneg fun x _ => mul_nonneg (w0 _) (sq_nonneg _))
  have ap y : 0<a y  := sqrt_pos.mpr
    (sum_pos' (fun x _ => mul_nonneg (w0 _) (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos hi (sq_pos_of_pos (wp _ _))⟩)
  have bp y : 0<b y  := inv_pos.mpr
    (sum_pos' (fun x _ => div_nonneg (w0 _) (wp _ _).le)
      ⟨i,mem_univ _,div_pos hi (wp _ _)⟩)
  have Apos : 0<A := sum_pos (fun y _ => ap y) univ_nonempty
  have Bpos : 0<B := sum_pos (fun y _ => bp y) univ_nonempty
  have bare (p q : Y → ℝ) (pq : ∑ y, p y=1) (qn : ∑ y, q y=1) (q0 : ∀ y, 0<q y) :
      chi p q = (∑ y, p y^2/q y)-1 := by
    have e y : (p y-q y)^2/q y = p y^2/q y-2*p y+q y := by field_simp [(q0 y).ne']; ring
    dsimp only [chi]; simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,pq,qn]; ring
  have f q (q0 : ∀ y, 0<q y) (qn : ∑ y, q y=1) : F q = (∑ y, (a y)^2/q y)-1 := by
    dsimp only [F]
    simp_rw [bare _ _ (row _) qn q0,mul_sub,mul_one,sum_sub_distrib,wn,mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [asq,sum_div]
    apply sum_congr rfl
    intro x _
    ring
  have g q (qn : ∑ y, q y=1) : G q = (∑ y, (q y)^2/b y)-1 := by
    dsimp only [G]
    simp_rw [bare _ _ qn (row _) (wp _),mul_sub,mul_one,sum_sub_distrib,wn,mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro y _
    dsimp [b]
    rw [div_inv_eq_mul,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have bound (u v : Y → ℝ) (v0 : ∀ y, 0<v y) (t : ℝ) :
      0 ≤ (∑ y, u y^2/v y)-2*t*(∑ y, u y)+t^2*(∑ y, v y) := by
    have eq y : (u y-t*v y)^2/v y = u y^2/v y-2*t*u y+t^2*v y := by field_simp [(v0 y).ne']; ring
    have h := sum_nonneg (s := univ) fun y _ => div_nonneg (sq_nonneg (u y-t*v y)) (v0 y).le
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum] at h; exact h
  have an : ∑ y, a y/A=1 := by rw [← sum_div]; exact div_self Apos.ne'
  have bn : ∑ y, b y/B=1 := by rw [← sum_div]; exact div_self Bpos.ne'
  have af := fun y => div_pos (ap y) Apos; have bf := fun y => div_pos (bp y) Bpos
  have fa : F (fun y => a y/A)=A^2-1 := by
    rw [f _ af an]
    simp_rw [show ∀ y, a y^2/(a y/A)=A*a y by intro y; field_simp [(ap y).ne']]
    rw [← mul_sum]
    ring
  have gb : G (fun y => b y/B)=1/B-1 := by
    rw [g _ bn]
    simp_rw [show ∀ y, (b y/B)^2/b y=b y/B^2 by intro y; field_simp [(bp y).ne',Bpos.ne']]
    rw [← sum_div]
    change B/B^2-1=_
    field_simp
  refine ⟨⟨⟨_,af,an,fa.symm⟩,?_⟩,⟨⟨_,fun y => (bf y).le,bn,gb.symm⟩,?_⟩,fa,gb⟩
  · rintro _ ⟨q,q0,qn,rfl⟩
    rw [f _ q0 qn]
    have h := bound a q q0 A
    rw [qn] at h
    change 0 ≤ _-2*A*A+A^2*1 at h
    linarith
  · rintro _ ⟨q,_,qn,rfl⟩
    rw [g _ qn]
    have h := bound q b bp (1/B)
    rw [qn] at h
    change 0 ≤ _-2*(1/B)*1+(1/B)^2*B at h
    rw [show (1/B)^2*B=1/B by field_simp] at h
    linarith

end InformationTheory
