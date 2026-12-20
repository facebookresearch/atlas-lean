/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sampling budgets for a product estimate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
estimates one oracle mean. The independent product, exact interaction variance and discrete budget
rule here are derived for a different estimand.
-/

@[expose] public section
namespace MathlibExt.Probability.ProductMeanBudgetSplit
open Finset

/-- **Relative risk of a product.** For real numbers $A,B,m,n$, put $r=A/m$ and $s=B/n$, with
real division (so a quotient by zero is $0$). The value is $r+s+rs$. When $m,n$ are positive
probe counts and $r,s$ are the variances of two independent estimates with mean one, this is
the variance of their product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
samples one oracle to estimate its mean. Here two separate mean estimates are multiplied. -/
noncomputable def risk (A B m n : ℝ) := A/m+B/n+(A/m)*(B/n)

/-- **Independent product risk.** Let $p,f$ be real functions on a finite type $I$ and $q,g$ real
functions on a finite type $J$, let $A,B,m,n$ be reals, and put $r=A/m$, $s=B/n$. Suppose
$\sum_i p_i=1$, $\sum_j q_j=1$, $\sum_i p_if_i=1$, $\sum_j q_jg_j=1$, $\sum_i p_if_i^2=1+r$ and
$\sum_j q_jg_j^2=1+s$. Then, under the product weights $p_iq_j$, the mean
$\sum_{i,j}p_iq_jf_ig_j$ is $1$ and the weighted squared error
$\sum_{i,j}p_iq_j(f_ig_j-1)^2$ about one is $r+s+rs$, the value of `risk A B m n`. The weights
need not be nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The
source uses variance to analyze sampling. Multiplicativity of the second moments gives the extra
variance term here. -/
theorem exactRisk {I J : Type*} [Fintype I] [Fintype J] (p f : I → ℝ) (q g : J → ℝ)
    (A B m n : ℝ) (u : ∑ i, p i = 1) (v : ∑ j, q j = 1)
    (h : (∑ i, p i * f i) = 1) (k : (∑ j, q j * g j) = 1)
    (s : (∑ i, p i * f i ^ 2) = 1 + A / m) (t : (∑ j, q j * g j ^ 2) = 1 + B / n) :
    (∑ i, ∑ j,(p i*q j)*(f i*g j))=1 ∧
      (∑ i, ∑ j,(p i*q j)*(f i*g j-1)^2)=risk A B m n := by
  have mean : (∑ i, ∑ j,(p i*q j)*(f i*g j))=1 := by
    simp_rw [show ∀ i j,(p i*q j)*(f i*g j)=(p i*f i)*(q j*g j) by intros; ring,
      ← mul_sum,k,mul_one,h]
  refine ⟨mean,?_⟩
  have ex i j : p i*q j*(f i*g j-1)^2 = p i*f i^2*(q j*g j^2) -
      (2*(p i*f i))*(q j*g j)+p i*q j := by ring
  simp_rw [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,t,k,v,mul_one,← sum_mul,s,← mul_sum,h,u]
  unfold risk; ring

private lemma cross (A B m n x y : ℝ) (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (tot : x + y = m + n) :
    risk A B m n ≤ risk A B x y ↔
      0 ≤ (x-m)*(((m+n)*B+A*B)*m*x-((m+n)*A+A*B)*n*y) := by
  let W := (m+n)*m*n*x*y
  have pos : 0 < W := by dsimp [W]; positivity
  have eq : W*(risk A B x y-risk A B m n) =
      (x-m)*(((m+n)*B+A*B)*m*x-((m+n)*A+A*B)*n*y) := by
    have e : y=m+n-x := by linarith only [tot]
    dsimp [W,risk]; field_simp; rw [e]; ring
  rw [← eq,mul_nonneg_iff_of_pos_left pos,sub_nonneg]

/-- **Global certificate from one-probe transfers.** Let the sample counts be positive
integers, their total fixed and the variance numerators nonnegative. Put $a=(m+n)A+AB$ and
$b=(m+n)B+AB$. The split minimizes the exact product risk iff moving one probe either way
cannot improve it, expressed by two denominator-free inequalities. The appropriate condition
becomes automatic at a boundary with only one probe left. Ties and zero variances are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The book
does not choose a split for this product. The adjacent-transfer characterization is a discrete
global risk certificate derived here. -/
theorem split (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (m n : ℕ) (pm : 0 < m) (pn : 0 < n) :
    let a := ((m:ℝ)+n)*A+A*B; let b := ((m:ℝ)+n)*B+A*B
    (∀ x y : ℕ, 0 < x → 0 < y → x+y=m+n → risk A B m n ≤ risk A B x y) ↔
      a*n*((n:ℝ)-1) ≤ b*m*((m:ℝ)+1) ∧ b*m*((m:ℝ)-1) ≤ a*n*((n:ℝ)+1) := by
  intro a b
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have cmp (x y : ℕ) (px : 0 < x) (py : 0 < y) (eq : x+y=m+n) :
      risk A B m n ≤ risk A B x y ↔ 0 ≤ ((x:ℝ)-m)*(b*m*x-a*n*y) :=
    cross _ _ _ _ _ _ (by exact_mod_cast pm) (by exact_mod_cast pn) (by exact_mod_cast px)
      (by exact_mod_cast py) (by exact_mod_cast eq)
  have aN : 0 ≤ a*n := by positivity
  have bM : 0 ≤ b*m := by positivity
  constructor
  · intro all; constructor
    · by_cases h : n=1
      · simp only [h,Nat.cast_one,sub_self,mul_zero,mul_one]; positivity
      · have py : 0 < n-1 := by omega
        have eq : m+1+(n-1)=m+n := by omega
        have z := (cmp (m+1) (n-1) (by omega) py eq).mp (all _ _ (by omega) py eq)
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at z; linarith
    · by_cases h : m=1
      · simp only [h,Nat.cast_one,sub_self,mul_zero,mul_one]; positivity
      · have px : 0 < m-1 := by omega
        have eq : m-1+(n+1)=m+n := by omega
        have z := (cmp (m-1) (n+1) px (by omega) eq).mp (all _ _ px (by omega) eq)
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at z; linarith
  · rintro ⟨right,left⟩ x y px py eq; apply (cmp x y px py eq).mpr
    rcases lt_trichotomy x m with l|l|l
    · have xx : (x:ℝ) ≤ m-1 := by exact_mod_cast (show (x:ℤ) ≤ (m:ℤ)-1 by omega)
      have yy : (n:ℝ)+1 ≤ y := by exact_mod_cast (show n+1 ≤ y by omega)
      apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast l.le))
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left xx bM).trans
        (left.trans (mul_le_mul_of_nonneg_left yy aN)))
    · simp [l]
    · have xx : (m:ℝ)+1 ≤ x := by exact_mod_cast (show m+1 ≤ x by omega)
      have yy : (y:ℝ) ≤ n-1 := by exact_mod_cast (show (y:ℤ) ≤ (n:ℤ)-1 by omega)
      apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast l.le))
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left yy aN).trans
        (right.trans (mul_le_mul_of_nonneg_left xx bM)))

end MathlibExt.Probability.ProductMeanBudgetSplit
