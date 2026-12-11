/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Real Finset

private theorem kl_affinity {Z : Type*} [Fintype Z] (p q : Z → ℝ)
    (hp : ∀ z, 0 < p z) (hq : ∀ z, 0 < q z) (pn : ∑ z, p z = 1) :
    -2*log (∑ z, √(p z)*√(q z)) ≤ ∑ z, p z*log (p z/q z) := by
  let f := fun z => √(q z)/√(p z)
  have a := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := p) (p := f)
    (fun z _ => (hp _).le) pn (fun z _ => div_pos (sqrt_pos_of_pos (hq z)) (sqrt_pos_of_pos (hp z)))
  have e z : p z*f z=√(p z)*√(q z) := by
    dsimp [f]; field_simp [(sqrt_pos_of_pos (hp z)).ne']; rw [sq_sqrt (hp z).le]; ring
  have l z : log (p z/q z) = -2*log (f z) := by
    dsimp [f]; rw [log_div (hp _).ne' (hq _).ne',
      log_div (sqrt_pos_of_pos (hq _)).ne' (sqrt_pos_of_pos (hp _)).ne',
      log_sqrt (hq _).le,log_sqrt (hp _).le]; ring
  simp only [smul_eq_mul,e] at a; simp_rw [l,mul_left_comm (p _) (-2),← mul_sum]; linarith

/-- **A Hellinger packing forces information in repeated observations.**
Choose uniformly from $M\ge1$ strictly positive probability laws on a nonempty finite alphabet
and take $n$ independent observations from the chosen law. If distinct rows have squared
Hellinger distance at least $d$ (the sum of squared differences of square roots), the
mutual information in nats is at least $\min\{nd/2,\log M\}-\log 2$. This also lower-bounds
the information capacity of any larger family containing the packing.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.1.3, Theorem 32.5, (32.18), pp. 609–610, for a fixed finite packing.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_packing_information {J Y : Type*} [Fintype J] [Nonempty J]
    [Fintype Y] [Nonempty Y] (W : J → Y → ℝ) (hw : ∀ i y, 0 < W i y)
    (wn : ∀ i, ∑ y, W i y = 1) (d : ℝ) (sep : ∀ i j, i ≠ j →
      d ≤ ∑ y, (√(W i y) - √(W j y)) ^ 2) (n : ℕ) :
    let m := (Fintype.card J : ℝ)
    let P := fun i (v : Fin n → Y) => ∏ k, W i (v k)
    let Q := fun v => (∑ i, P i v)/m
    min (n*d/2) (log m)-log 2 ≤ (∑ i, ∑ v, P i v*log (P i v/Q v))/m := by
  classical
  intro m P Q
  have m0 : 0<m := Nat.cast_pos.mpr Fintype.card_pos
  have p0 i v : 0<P i v := prod_pos fun k _ => hw _ _
  have p1 i : ∑ v, P i v=1 := by
    dsimp only [P]; rw [← Fintype.prod_sum (fun (_ : Fin n) y => W i y)]; simp [wn]
  have q0 v : 0<Q v := div_pos (sum_pos (fun i _ => p0 i v) univ_nonempty) m0
  have q1 : ∑ v, Q v=1 := by dsimp only [Q]; rw [← sum_div,sum_comm]; simp [p1,m,m0.ne']
  let a := fun v => (∑ i, √(P i v))/m
  let S := ∑ v, a v*√(Q v)
  have s0 : 0<S := sum_pos (fun v _ => mul_pos
    (div_pos (sum_pos (fun i _ => sqrt_pos_of_pos (p0 i v)) univ_nonempty) m0)
    (sqrt_pos_of_pos (q0 v))) univ_nonempty
  have lb := kl_affinity (fun z : J × (Fin n → Y) => P z.1 z.2/m) (fun z => Q z.2/m)
    (fun z => div_pos (p0 _ _) m0) (fun z => div_pos (q0 _) m0)
    (by rw [Fintype.sum_prod_type]; simp [← sum_div,p1,m,m0.ne'])
  have affinity : (∑ z : J × (Fin n → Y), √(P z.1 z.2/m)*√(Q z.2/m)) = S := by
    rw [Fintype.sum_prod_type,sum_comm]; apply sum_congr rfl; intro v _; dsimp only [a]
    simp_rw [sqrt_div (p0 _ _).le,sqrt_div (q0 _).le,div_mul_div_comm,← sq,sq_sqrt m0.le,
      ← sum_div,← sum_mul]; ring
  simp only [affinity,Fintype.sum_prod_type,div_div_div_cancel_right₀ m0.ne',
    div_mul_eq_mul_div,← sum_div] at lb
  let H := fun i j => ∑ y, √(W i y)*√(W j y)
  have aff i j : ∑ v, √(P i v)*√(P j v) = H i j^n := by
    dsimp only [P]; simp_rw [sqrt_prod _ (fun _ _ => (hw _ _).le),← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) y => √(W i y)*√(W j y))]; simp [H]
  have off i j (ne : i≠j) : H i j^n ≤ exp (-(n:ℝ)*d/2) := by
    have e y : (√(W i y)-√(W j y))^2 = W i y+W j y-2*(√(W i y)*√(W j y)) := by
      nlinarith [sq_sqrt (hw i y).le,sq_sqrt (hw j y).le]
    have h := sep i j ne; simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,wn] at h
    have non : 0 ≤ H i j := sum_nonneg fun y _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have upper : H i j ≤ exp (-d/2) := by dsimp only [H]; linarith [add_one_le_exp (-d/2)]
    have pow := pow_le_pow_left₀ non upper n; rw [← exp_nat_mul] at pow
    convert pow using 1; congr 1; ring
  have diag i : H i i=1 := by dsimp only [H]; simpa only [← sq,sq_sqrt (hw i _).le] using wn i
  have cs := sum_mul_sq_le_sq_mul_sq univ a (fun v => √(Q v))
  simp only [sq_sqrt (q0 _).le,q1,mul_one] at cs
  have sumsq : ∑ v, a v^2 = (∑ i, ∑ j, H i j^n)/m^2 := by
    dsimp only [a]; simp_rw [div_pow,← sum_div]; congr 1; simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]; simp_rw [aff]
    apply sum_congr rfl; intro j _
    congr 1; dsimp only [H]; apply sum_congr rfl; intro y _; ring
  have row i : ∑ j, H i j^n ≤ 1+m*exp (-(n:ℝ)*d/2) := by
    have e j : H i j^n ≤ (if j=i then 1 else 0)+exp (-(n:ℝ)*d/2) := by
      by_cases h : j=i; · simp [h,diag,(exp_pos _).le]
      simpa [h] using off i j (Ne.symm h)
    simpa [sum_add_distrib,m] using sum_le_sum (s := univ) fun j _ => e j
  have est : S^2 ≤ 1/m+exp (-(n:ℝ)*d/2) := by
    rw [sumsq] at cs; refine cs.trans ?_; rw [div_le_iff₀ (sq_pos_of_pos m0)]
    have h := sum_le_sum (s := univ) fun i _ => row i
    simp only [sum_const,card_univ,nsmul_eq_mul] at h; change _ ≤ m*(1+m*_) at h
    convert h using 1; field_simp
  let t := min ((n:ℝ)*d/2) (log m)
  have inv : 1/m ≤ exp (-t) := by
    rw [← exp_log m0,one_div,← exp_neg]; exact exp_le_exp.mpr (neg_le_neg (min_le_right ..))
  have tail : exp (-(n:ℝ)*d/2) ≤ exp (-t) := exp_le_exp.mpr
    (by dsimp only [t]; linarith [min_le_left ((n:ℝ)*d/2) (log m)])
  have cmp := log_le_log (sq_pos_of_pos s0)
    (est.trans (show 1/m+exp (-(n:ℝ)*d/2) ≤ 2*exp (-t) by linarith))
  rw [log_pow,log_mul (by norm_num) (exp_pos _).ne',log_exp] at cmp
  change t-log 2 ≤ _; norm_num at cmp
  exact (by linarith only [cmp] : t-log 2 ≤ -2*log S).trans lb

end InformationTheory
