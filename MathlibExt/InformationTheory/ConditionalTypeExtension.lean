/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real ProbabilityTheory

/-- **Conditional sampling extends a nearly typical finite-alphabet word.**
A fixed word of positive length $n$ has $m_a$ occurrences of each context $a$ in a finite
alphabet. In those positions draw new symbols independently from a row law $K_a$ on a finite
alphabet. Compare the resulting joint frequencies with $q_aK_a(x)$ for a target context law
$q$. Their expected total variation is at most the TV of the original context frequencies
from $q$, plus $\sum_{a,x}\sqrt{m_a K_a(x)(1-K_a(x))}/(2n)$. The extra term is at most the
product of the two alphabet sizes divided by $2\sqrt n$. Contexts may themselves be pairs.
The same inequality between half-sums of absolute differences also holds for arbitrary real
reference context weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.2, Proposition 25.7 and proof, pp. 501–502, for asymptotic joint
typicality in expected total variation under conditional sampling. The fixed-count bound with
its explicit variance and alphabet-size terms, also valid for real reference weights, is
proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_type_extension {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : A → ℕ) {n : ℕ} (hn : 0 < n) (len : ∑ a, m a = n) (q : A → ℝ) (K : A → X → ℝ)
    (hk : ∀ a x, 0 ≤ K a x) (kn : ∀ a, ∑ x, K a x = 1) :
    let expected := (∑ a, ∑ x, ∑ v ∈ piAntidiag univ (m a),
      |(v x:ℝ)/n-q a*K a x| *multinomialReal (m a) (K a) v)/2
    let old := (∑ a, |(m a:ℝ)/n-q a|)/2
    let extra := (∑ a, ∑ x, √((m a:ℝ)*K a x*(1-K a x)))/(2*n)
    expected ≤ old+extra ∧ extra ≤ (Fintype.card A*Fintype.card X : ℝ)/(2*√n) := by
  intro expected old extra
  have n0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have kle a x : K a x ≤ 1 :=
    (single_le_sum (fun i (_ : i∈univ) => hk a i) (mem_univ x)).trans_eq (kn a)
  have nle a : (m a:ℝ) ≤ n := by
    exact_mod_cast (single_le_sum (fun i (_ : i∈univ) => Nat.zero_le (m i))
      (mem_univ a)).trans_eq len
  have row a x :
      (∑ v ∈ piAntidiag univ (m a), |(v x:ℝ)/n-q a*K a x| *multinomialReal (m a) (K a) v) ≤
      |(m a:ℝ)/n-q a| *K a x+√((m a:ℝ)*K a x*(1-K a x))/n := by
    let S : Finset (X → ℕ) := piAntidiag univ (m a); let w := multinomialReal (m a) (K a)
    let g := fun v : X → ℕ => (v x:ℝ)-(m a:ℝ)*K a x
    have w0 v : 0 ≤ w v := multinomialReal_nonneg (hk a) _
    have mass : ∑ v ∈ S, w v = 1 := sum_multinomialReal (kn a)
    have var : ∑ v ∈ S, g v^2*w v = (m a:ℝ)*K a x*(1-K a x) := by
      have z := sum_covariance_multinomialReal (N := m a) (kn a) (hk a) x x
      simp only [ite_true] at z; dsimp only [g]
      rw [show (m a:ℝ)*K a x*(1-K a x) = (m a:ℝ)*(K a x-K a x*K a x) by ring]
      simpa only [sq] using z
    have cs := sum_mul_sq_le_sq_mul_sq S (fun v => |g v| *√(w v)) (fun v => √(w v))
    simp_rw [mul_assoc,← sq,sq_sqrt (w0 _),mul_pow,sq_abs] at cs
    simp only [sq_sqrt (w0 _),mass,var,mul_one] at cs
    have absle := le_sqrt_of_sq_le cs
    have atom v : |(v x:ℝ)/n-q a*K a x| ≤ |(m a:ℝ)/n-q a| *K a x+|g v|/n := by
      have eq : (v x:ℝ)/n-q a*K a x = ((m a:ℝ)/n-q a)*K a x+g v/n := by dsimp only [g]; ring
      rw [eq]; simpa [abs_mul,abs_div,abs_of_nonneg (hk a x),abs_of_pos n0] using
        abs_add_le (((m a:ℝ)/n-q a)*K a x) (g v/n)
    have h := sum_le_sum (s := S) fun v _ => mul_le_mul_of_nonneg_right (atom v) (w0 v)
    simp only [add_mul,sum_add_distrib,← mul_sum,mass,mul_one,div_mul_eq_mul_div,← sum_div] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right absle n0.le))
  constructor
  · dsimp only [expected,old,extra]
    have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun x _ => row a x
    simp only [sum_add_distrib,← mul_sum,kn,mul_one,← sum_div] at h
    apply (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq; ring
  · have ub a x : √((m a:ℝ)*K a x*(1-K a x)) ≤ √n := by
      apply sqrt_le_sqrt; exact ((mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
        (hk _ _)) (by linarith [hk a x])).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
        (kle a x))).trans (nle a)
    dsimp only [extra]
    have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun x _ => ub a x
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    calc _ ≤ ((Fintype.card A:ℝ)*((Fintype.card X:ℝ)*√n))/(2*n) :=
           div_le_div_of_nonneg_right h (by positivity)
         _ = _ := by
           have e := sq_sqrt n0.le; have z := sqrt_pos_of_pos n0; field_simp; ring_nf; rw [e]

end InformationTheory
