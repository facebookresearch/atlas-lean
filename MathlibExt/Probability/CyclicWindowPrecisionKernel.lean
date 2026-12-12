/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Precision of cyclic window sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical means, p. 24; §3.5.4, variance of sums, pp. 68–69. Vadhan analyzes sample
averages and their variance. The cyclic window overlap model and its optimal weights are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.CyclicWindowPrecisionKernel
open Finset

/-- **Total weight of windows covering one site.** A window ending at $j$
contains the $k$ sites ending there, with cyclic multiplicity if it winds around the cycle.
For a fixed site $i$, the contributing ends are $i$ through $i+k-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical means, p. 24; §3.5.4, variance of sums, pp. 68–69. Vadhan uses finite averages
of sampled values. This cyclic coverage coefficient is defined here. -/
def cover {n : ℕ} (k : ℕ) (a : ZMod n → ℝ) (i : ZMod n) := ∑ j ∈ range k,a (i+j)

/-- **Shift invariance classifies minimum-variance cyclic window mixtures.**
Give the window ends real weights of total one. With uncorrelated, unit-variance site
scores the variance of the weighted sum is the sum of squared site coverages. Its excess
over $k^2/n$ is exactly the squared deviation of coverages from $k/n$. The minimum holds
precisely when a shift by $k$ preserves the end weights. At equality the estimator acts on
every input as $k/n$ times its site sum. No coprimality assumption or positivity of the
weights is needed; repeated sites in a long window keep their multiplicities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical means, p. 24; §3.5.4, variance of sums, pp. 68–69. Vadhan computes variances of
finite averages. The overlap energy and its complete equality criterion are proved here. -/
theorem precision (n k : ℕ) [NeZero n] (a : ZMod n → ℝ) (mass : (∑ i, a i) = 1) :
    let C := cover k a; let c : ℝ := k/n
    (∑ i,C i^2)-(k:ℝ)^2/n=(∑ i,(C i-c)^2) ∧
      ((∑ i,C i^2)=(k:ℝ)^2/n ↔ ∀ i,a (i+k)=a i) ∧
      ((∀ i,a (i+k)=a i) ↔ ∀ x : ZMod n → ℝ,(∑ i,C i*x i)=c*∑ i,x i) := by
  classical
  intro C c
  have nz : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have span : (∑ i,C i)=(k:ℝ) := by
    dsimp [C,cover]; rw [sum_comm]; have e (j : ℕ) : (∑ i,a (i+j))=1 :=
      (Equiv.sum_comp (Equiv.addRight (j : ZMod n)) a).trans mass
    simp [e]
  have delta (i : ZMod n) : C (i+1)-C i=a (i+k)-a i := by
    have h : ∀ t : ℕ,cover t a (i+1)-cover t a i=a (i+t)-a i := by
      intro t; induction t with
      | zero => simp [cover]
      | succ t ih =>
        have s (j : ZMod n) : cover (t+1) a j=cover t a j+a (j+t) := sum_range_succ ..
        rw [s,s,Nat.cast_succ]; rw [show i+1+(t:ZMod n)=i+(t+1) by ring]; linarith only [ih]
    exact h k
  have flat : (∀ i,a (i+k)=a i) ↔ ∀ i,C i=c := by
    constructor
    · intro period
      have next i : C (i+1)=C i := by have h := delta i; rw [period,sub_self] at h; linarith
      have atNat (j : ℕ) : C (j:ZMod n)=C 0 := by induction j with
                                                   | zero => simp
                                                   | succ j ih => rw [Nat.cast_succ,next,ih]
      have eq i : C i=C 0 := by simpa only [ZMod.natCast_zmod_val] using atNat i.val
      have s := span; simp_rw [eq] at s; simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at s
      intro i; rw [eq]; dsimp only [c]; apply (eq_div_iff nz).mpr; linarith only [s]
    · intro f i; have h := delta i; simp only [f,sub_self] at h; linarith
  have energy : (∑ i,C i^2)-(k:ℝ)^2/n=(∑ i,(C i-c)^2) := by
    have cell i : (C i-c)^2=C i^2-2*c*C i+c^2 := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,span]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]; dsimp [c]; field_simp; ring
  refine ⟨energy,?_,?_⟩
  · rw [flat]; constructor
    · intro e; rw [e,sub_self] at energy; intro i; have z := (sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (C j-c))).mp energy.symm i (mem_univ i)
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp z)
    · intro f; apply sub_eq_zero.mp; rw [energy]
      simp only [f,sub_self,zero_pow (by decide : 2≠0),sum_const_zero]
  · rw [flat]; constructor
    · intro f x; simp only [f,mul_sum]
    · intro h i; simpa using h (fun j ↦ if j=i then 1 else 0)

end MathlibExt.Probability.CyclicWindowPrecisionKernel
