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
# Mean drift under repeated empirical resampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
samples repeatedly from a fixed oracle population. Here the empirical population replaces its
parent after each generation; the finite-generation drift is local.
-/

@[expose] public section
namespace MathlibExt.Probability.IteratedBootstrapMeanDrift
open Finset

/-- **Uniform one-index average.** On a population of positive size $n$, average a
real function over its index. Repeated equal values still get distinct tickets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68.
Algorithm 2.24 samples an oracle uniformly. Here the index enumerates the current empirical
population. -/
noncomputable def avg {n : ℕ} (f : Fin n → ℝ) := (∑ i,f i)/(n:ℝ)

/-- **Independent resampling operator.** Evaluate a statistic on $k$ independent draws
with replacement from the supplied population. Starting with no draws, add a fresh uniformly
chosen observation at the front at each step. Repeated full generations use $k=n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
averages independent samples from a fixed population. Here the resulting vector can be sampled
again. -/
noncomputable def draw {n : ℕ} (x : Fin n → ℝ) : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0,F => F (fun j ↦ Fin.elim0 j)
  | k+1,F => avg (fun i ↦ draw x k (fun v ↦ F (Fin.cons (x i) v)))

/-- **Terminal expectation under iterated bootstrapping.** Replace all $n$ observations
at each generation by independent draws from the preceding empirical population. Generation
zero returns the statistic on the original array. There is no resampling from an external
fixed law after the process starts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The
source considers a single sampling stage. The feedback through each new empirical population is
defined here. -/
noncomputable def generations {n : ℕ} : ℕ → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0,F,x => F x
  | t+1,F,x => draw x n (generations t F)

private lemma linear {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : ℕ) (F G : (Fin k → ℝ) → ℝ)
    (a b c : ℝ) : draw x k (fun v ↦ a*F v+b*G v+c)=a*draw x k F+b*draw x k G+c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [draw]; simp_rw [ih]; unfold avg
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp

private lemma sums {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : ℕ) :
    let μ := avg x; let q := avg (fun i ↦ (x i)^2)
    draw x k (fun v ↦ ∑ i,v i)=k*μ ∧ draw x k (fun v ↦ ∑ i,(v i)^2)=k*q ∧
      draw x k (fun v ↦ (∑ i,v i)^2)=k*q+(k:ℝ)*(k-1)*μ^2 := by
  intro μ q
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have sx : (∑ i,x i)=n*μ := by dsimp [μ,avg]; field_simp
  have sq : (∑ i,(x i)^2)=n*q := by dsimp [q,avg]; field_simp
  induction k with
  | zero => simp [draw]
  | succ k ih =>
    have one (i : Fin n) : draw x k (fun v ↦ x i+∑ j,v j)=
        1*draw x k (fun v ↦ ∑ j,v j)+0*draw x k (fun _ ↦ 0)+x i := by
      rw [← linear]; congr 1; funext; ring
    have two (i : Fin n) : draw x k (fun v ↦ (x i)^2+∑ j,(v j)^2)=
        1*draw x k (fun v ↦ ∑ j,(v j)^2)+0*draw x k (fun _ ↦ 0)+(x i)^2 := by
      rw [← linear]; congr 1; funext; ring
    have three (i : Fin n) : draw x k (fun v ↦ (x i+∑ j,v j)^2)=
        1*draw x k (fun v ↦ (∑ j,v j)^2)+(2*x i)*draw x k (fun v ↦ ∑ j,v j)+(x i)^2 := by
      rw [← linear]; congr 1; funext; ring
    simp only [draw,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]; simp_rw [one,two,three]
    simp only [ih.1,ih.2.1,ih.2.2,one_mul,zero_mul,add_zero,avg,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,sx,sq,← mul_sum,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩ <;> field_simp; ring

/-- **Exact mean drift and remaining variance.** For a nonempty population resampled at
its original size, the expected empirical mean stays fixed. The expected empirical second
moment does too. The mean square of the empirical mean rises from its original square toward
the original second moment, leaving precisely the original within-population variance times
$(1-1/n)^t$ after $t$ generations. This uses variance with denominator $n$, not the unbiased
sample-variance convention. Subtracting the initial squared mean gives the mean-square drift.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Lemma
3.27 uses variance about a fixed mean. The geometric variance transfer over successive random
empirical populations is derived here. -/
theorem drift {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℕ) :
    let Q := fun v : Fin n → ℝ ↦ avg (fun i ↦ (v i)^2)
    generations t avg x=avg x ∧ generations t Q x=Q x ∧
      generations t (fun v ↦ (avg v)^2) x=Q x-(1-1/(n:ℝ))^t*(Q x-(avg x)^2) := by
  intro Q
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have scaled (v : Fin n → ℝ) (F : (Fin n → ℝ) → ℝ) (a : ℝ) :
      draw v n (fun z ↦ a*F z)=a*draw v n F := by simpa using linear v n F (fun _ ↦ 0) a 0 0
  have step (v : Fin n → ℝ) : draw v n avg=avg v ∧ draw v n Q=Q v ∧
      draw v n (fun z ↦ (avg z)^2)=Q v/(n:ℝ)+(1-1/(n:ℝ))*(avg v)^2 := by
    obtain ⟨h,k,l⟩ := sums v n
    have m (z : Fin n → ℝ) : avg z=(1/(n:ℝ))*(∑ i,z i) := by unfold avg; ring
    have q (z : Fin n → ℝ) : Q z=(1/(n:ℝ))*(∑ i,(z i)^2) := by dsimp [Q,avg]; ring
    have r (z : Fin n → ℝ) : (avg z)^2=(1/(n:ℝ))^2*(∑ i,z i)^2 := by rw [m,mul_pow]
    change draw v n (fun z ↦ avg z)=_ ∧ draw v n (fun z ↦ Q z)=_ ∧ _
    constructor
    · conv_lhs => arg 3; ext z; rw [m]
      rw [scaled,h]; field_simp
    constructor
    · conv_lhs => arg 3; ext z; rw [q]
      rw [scaled,k]; dsimp [Q]; field_simp
    · conv_lhs => arg 3; ext z; rw [r]
      rw [scaled,l]; dsimp only [Q]; field_simp
  induction t generalizing x with
  | zero => simp [generations]
  | succ t ih =>
    let c := (1-1/(n:ℝ))^t
    have a : generations t avg=avg := funext fun v ↦ (ih v).1
    have b : generations t Q=Q := funext fun v ↦ (ih v).2.1
    have z : generations t (fun v ↦ (avg v)^2)=(fun v ↦ (1-c)*Q v+c*(avg v)^2+0) := by
      funext v; rw [(ih v).2.2]; dsimp [c]; ring
    constructor
    · change draw x n (generations t avg)=_; rw [a,(step x).1]
    constructor
    · change draw x n (generations t Q)=_; rw [b,(step x).2.1]
    · change draw x n (generations t (fun v ↦ (avg v)^2))=_
      rw [z,linear,(step x).2.1,(step x).2.2,pow_succ]; dsimp [c]; ring

end MathlibExt.Probability.IteratedBootstrapMeanDrift
