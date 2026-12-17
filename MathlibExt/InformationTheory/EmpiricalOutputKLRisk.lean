/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Finset Real

private lemma centered_column {X : Type*} [Fintype X] (p z : X → ℝ) (hp : ∑ x, p x = 1)
    (hz : ∑ x, p x * z x = 0) (n : ℕ) :
    (∑ c : Fin n → X, (∏ i, p (c i))*(∑ i, z (c i))) = 0 ∧
    (∑ c : Fin n → X, (∏ i, p (c i))*(∑ i, z (c i))^2) = n*∑ x, p x*(z x)^2 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let w := fun c : Fin n → X => ∏ i, p (c i)
    let s := fun c : Fin n → X => ∑ i, z (c i)
    have hw : ∑ c, w c = 1 := by rw [← Fintype.sum_pow p n,hp,one_pow]
    have split (f : ℝ → ℝ) :
        (∑ c : Fin (n+1) → X, (∏ i, p (c i))*f (∑ i, z (c i))) =
        ∑ x, ∑ c, p x*w c*f (z x+s c) := by
      let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
      rw [← e.sum_comp (fun c => (∏ i, p (c i))*f (∑ i, z (c i))), Fintype.sum_prod_type]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro c _
      simp [e, Fin.prod_univ_succ, Fin.sum_univ_succ,w,s]
    change (∑ c, w c*s c) = 0 ∧ (∑ c, w c*(s c)^2) = _ at ih
    constructor
    · have sp := split id; simp only [id_eq] at sp; rw [sp]
      simp_rw [show ∀ x c, p x*w c*(z x+s c) = w c*(p x*z x)+p x*(w c*s c) by intro; intros; ring]
      simp only [sum_add_distrib,← sum_mul,← mul_sum,hw,ih.1,one_mul,mul_zero,add_zero,hz]
    · rw [split (fun x => x^2)]
      have alg (x c) : p x*w c*(z x+s c)^2 = w c*(p x*(z x)^2) +
          (2*p x*z x)*(w c*s c) + p x*(w c*(s c)^2) := by ring
      simp_rw [alg]; simp only [sum_add_distrib,← sum_mul,← mul_sum,hw,ih.1,ih.2,one_mul,
        hp,mul_zero,add_zero,Nat.cast_add,Nat.cast_one]; ring

/-- **KL risk of an empirical channel output.** Let the input and output alphabets be finite,
let $p$ be an input law and $K$ a channel, and suppose every output letter has positive mass
$q(y)=\sum_x p(x)K(x,y)$. Write $I=\sum_y\sum_x p(x)(K(x,y)-q(y))^2/q(y)$ for the chi-square
information. Sample $n>0$ input symbols independently from $p$ and average their channel rows.
The expected Pearson divergence of the resulting output law from the population output law is
exactly $I$ divided by $n$. Its expected KL divergence is at most the natural logarithm of one
plus that ratio.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.9, Proposition 7.17, (7.54) and its proof, pp. 136–137. Here the alphabets
are finite and the marginal output masses are positive.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_output_kl_risk {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ)
    (K : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hK : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y = 1) (hq : ∀ y, 0 < ∑ x, p x * K x y) (n : ℕ) (hn : 0 < n) :
    let q := fun y => ∑ x, p x*K x y
    let I := ∑ y, (∑ x, p x*(K x y-q y)^2) / q y
    let R := fun (c : Fin n → X) y => (∑ i, K (c i) y) / n
    let w := fun c : Fin n → X => ∏ i, p (c i)
    (∑ c, w c*∑ y, (R c y-q y)^2/q y) = I/n ∧
      (∑ c, w c*∑ y, R c y*log (R c y/q y)) ≤ log (1+I/n) := by
  classical
  intro q I R w
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : ∑ c, w c = 1 := by rw [← Fintype.sum_pow p n,hp1,one_pow]
  have hq1 : ∑ y, q y = 1 := by dsimp [q]; rw [sum_comm]; simpa [← mul_sum,hK1] using hp1
  have r1 (c) : ∑ y, R c y = 1 := by
    dsimp [R]; rw [← sum_div,sum_comm]; simp [hK1,np.ne']
  have r0 (c y) : 0 ≤ R c y := div_nonneg (sum_nonneg fun i _ => hK _ _) np.le
  have chi : (∑ c, w c*∑ y, (R c y-q y)^2/q y) = I/n := by
    simp only [mul_sum]; rw [sum_comm]; dsimp only [I]; rw [sum_div]
    apply sum_congr rfl; intro y _
    let z := fun x => K x y-q y
    have hmean : ∑ x, p x * z x = 0 := by simp [z,mul_sub,sum_sub_distrib,← sum_mul,hp1,q]
    have h := (centered_column p z hp1 hmean n).2
    have diff (c) : R c y-q y = (∑ i, z (c i))/n := by
      simp only [z,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,R]
      field_simp
    simp_rw [diff, div_pow, ← mul_div_assoc]; rw [← sum_div,← sum_div,h]; dsimp only [z]; field_simp
  refine ⟨chi,?_⟩
  let C := 1+I/n
  have i0 : 0 ≤ I := sum_nonneg fun y _ => div_nonneg
    (sum_nonneg fun x _ => mul_nonneg (hp _) (sq_nonneg _)) (hq y).le
  have c0 : 0 < C := by dsimp [C]; positivity
  have atom (r q : ℝ) (hr : 0 ≤ r) (hq : 0 < q) :
      r*log (r/q) ≤ r*log C + ((r-q)^2/q + 2*r-q)/C - r := by
    rcases hr.eq_or_lt with h | h
    · subst r; simp [hq.ne',sq]
    · have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (div_pos h hq) c0)) h.le
      rw [log_div (div_pos h hq).ne' c0.ne'] at hh
      have eq : r*(r/q/C) = ((r-q)^2/q+2*r-q)/C := by field_simp; ring
      linarith [eq]
  have row (c) : (∑ y, R c y*log (R c y/q y)) ≤
      log C + ((∑ y, (R c y-q y)^2/q y)+1)/C - 1 := by
    apply (sum_le_sum (s := univ) fun y _ => atom _ _ (r0 c y) (hq y)).trans_eq
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,r1,one_mul,← sum_div,sum_sub_distrib,
      sum_add_distrib,← mul_sum,r1,hq1]; ring
  apply (sum_le_sum (s := univ) fun c _ => mul_le_mul_of_nonneg_left (row c)
    (prod_nonneg fun i _ => hp _)).trans_eq
  change (∑ c, w c*(log C + ((∑ y, (R c y-q y)^2/q y)+1)/C-1)) = log C
  simp only [mul_sub,mul_add,← mul_div_assoc,mul_one,sum_sub_distrib,sum_add_distrib,← sum_div,
    ← sum_mul,hw,one_mul,chi]; dsimp [C]; field_simp; ring

end InformationTheory
