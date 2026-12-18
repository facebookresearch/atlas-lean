/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace InformationTheory

open Real Finset

/-- **Too few importance samples can miss most of the target mass.**
Let $p$ and $q$ be positive proposal and target laws on a finite alphabet, write $r=q/p$ and
$L=D(q\Vert p)$ in nats, and draw $n>0$ independent samples from $p$. For real $t$ with
$n\le e^{L-t}$ and $0<\delta<1$, the probability that the empirical average of $r$ reaches
$1-\delta$ is at most $e^{-t/2}+q\{\log r\le L-t/2\}/(1-\delta)$. The probability on the
left uses the proposal product law; the truncated mass on the right uses the target law.

Sources: S. Chatterjee and P. Diaconis, "The sample size required in importance sampling",
arXiv:1511.01437v3, Theorem 1.1 (second inequality), p. 3 (not read; unverified), for the
statement; the finite alphabet with positive laws, the condition $n\le e^{L-t}$ in place of
equality and real $t$ are derived here. Y. Polyanskiy and Y. Wu, *Information Theory: From
Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.28(b), p. 337,
which asks for the bound for $t\ge0$ with a proposal-law tail probability in place of the
target-law mass.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem importance_undersampling {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (n : ℕ) (hn : 0 < n) (t δ : ℝ) (hd : δ ∈ Set.Ioo 0 1) :
    let r := fun x => q x / p x
    let L := ∑ x, q x * log (r x)
    let W := fun z : Fin n → X => ∏ i, p (z i)
    let avg := fun z : Fin n → X => (∑ i, r (z i)) / n
    let low := fun x => log (r x) ≤ L - t / 2
    (n : ℝ) ≤ exp (L - t) →
      (∑ z, W z * (if 1 - δ ≤ avg z then 1 else 0)) ≤
        exp (-t / 2) + (∑ x, if low x then q x else 0) / (1 - δ) := by
  classical
  intro r L W avg low size
  let cut := exp (L-t/2)
  let h := fun x => if low x then (0:ℝ) else 1
  let f := fun x => if low x then r x else 0
  have rp x : 0<r x := div_pos (hq _) (hp _)
  have f0 x : 0≤f x := by dsimp [f]; split <;> first | exact (rp x).le | rfl
  have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have d0 := sub_pos.mpr hd.2
  have ev (a : X → ℝ) (i : Fin n) : (∑ z, W z * a (z i)) = ∑ x, p x*a x := by
    let k := fun (j : Fin n) x => p x*(if j=i then a x else 1)
    have fac (z : Fin n → X) : W z*a (z i) = ∏ j, k j (z j) := by
      dsimp only [k,W]; rw [prod_mul_distrib]; simp
    have one j : (∑ x,k j x) = if j=i then ∑ x,p x*a x else 1 := by
      by_cases e : j=i
      · simp [k,e]
      · simpa only [k,ite_eq_right e,mul_one] using pn
    simp_rw [fac]; rw [← Fintype.prod_sum]; simp_rw [one]; simp
  have eval (a : X → ℝ) : (∑ z, W z*(∑ i, a (z i))) = n*∑ x, p x*a x := by
    simp_rw [mul_sum]; rw [sum_comm]; simp_rw [ev]; simp [mul_sum]
  have atom (z : Fin n → X) : (if 1-δ ≤ avg z then (1:ℝ) else 0) ≤
      (∑ i,h (z i))+(∑ i,f (z i))/n/(1-δ) := by
    have sf := sum_nonneg (s := univ) fun i _ => f0 (z i)
    have hh x : 0≤h x := by dsimp [h]; split <;> norm_num
    have sh := sum_nonneg (s := univ) fun i _ => hh (z i)
    split <;> rename_i acc
    · by_cases all : ∀ i, low (z i)
      · have eq : (∑ i,f (z i))/n=avg z := by simp [f,all,avg]
        rw [eq]; linarith [(one_le_div d0).mpr acc]
      · push Not at all; obtain ⟨i,hi⟩ := all
        have ub := single_le_sum (fun j _ => hh (z j)) (mem_univ i)
        rw [show h (z i)=1 from ite_eq_right hi] at ub
        linarith [div_nonneg (div_nonneg sf n0.le) d0.le]
    · positivity
  have hh x : p x*h x ≤ q x/cut := by
    dsimp only [h]; split <;> rename_i z
    · simp only [mul_zero]; exact div_nonneg (hq _).le (exp_pos _).le
    · have gt : cut < r x := (lt_log_iff_exp_lt (rp x)).mp (lt_of_not_ge z)
      have k := (lt_div_iff₀ (hp x)).mp gt; rw [mul_one]; apply (le_div_iff₀ (exp_pos _)).mpr
      linarith
  have hs := sum_le_sum (s := univ) fun x _ => hh x
  rw [← sum_div,qn] at hs
  have ff x : p x*f x = if low x then q x else 0 := by
    dsimp only [f]; split <;> first | dsimp [r]; field_simp [(hp x).ne'] | ring
  have z := sum_le_sum (s := univ) fun (x : Fin n → X) _ => mul_le_mul_of_nonneg_left (atom x)
    (show 0 ≤ W x from prod_nonneg (fun i _ => (hp (x i)).le))
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,eval,ff] at z
  have count : (n:ℝ)*(1/cut) ≤ exp (-t/2) := by
    rw [mul_one_div,div_le_iff₀ (exp_pos _),← exp_add]; convert size using 2; ring
  have cancel (v : ℝ) : (n:ℝ)*v/n = v := by field_simp
  rw [cancel] at z; linarith [mul_le_mul_of_nonneg_left hs n0.le]

end InformationTheory
