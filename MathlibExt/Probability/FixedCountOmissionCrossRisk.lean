/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Pair errors in fixed-size missing-mass estimation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite oracle samples, p. 24; §3.5.4, sample second moments, pp. 68–69. Vadhan samples
independently and discusses second-moment estimates. The omitted-label estimator and its
fixed-count pair-interaction formula are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FixedCountOmissionCrossRisk

/-- **Two marked counts after independent draws.** Each draw has two mutually
exclusive marked outcomes of probabilities $p,q$, with the remaining probability on other
labels. The entry at $(i,j)$ is the mass of seeing precisely those two counts after $n$ draws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite oracle samples, p. 24; §3.5.4, sample second moments, pp. 68–69. Vadhan
samples independently from a finite domain. This two-count recurrence is defined here. -/
noncomputable def mass (p q : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,i,j => if i=0 ∧ j=0 then 1 else 0
  | n+1,i,j => (1-p-q)*mass p q n i j + (if i=0 then 0 else p*mass p q n (i-1) j) +
    (if j=0 then 0 else q*mass p q n i (j-1))

private theorem small (p q : ℝ) (k : ℕ) :
    let r := 1-p-q; let M := mass p q
    M k 0 0=r^k ∧ M (k+1) 1 0=(k+1:ℝ)*p*r^k ∧ M (k+1) 0 1=(k+1:ℝ)*q*r^k ∧
      M (k+2) 1 1=(k+2:ℝ)*(k+1)*p*q*r^k := by
  intro r M
  have zz n : M n 0 0=r^n := by
    induction n with
    | zero => simp [M,mass]
    | succ n ih => change r*M n 0 0+0+0=_; rw [ih,pow_succ]; ring
  have singles n : M (n+1) 1 0=(n+1:ℝ)*p*r^n ∧ M (n+1) 0 1=(n+1:ℝ)*q*r^n := by
    induction n with
    | zero => simp [M,mass]
    | succ n ih =>
      constructor
      · change r*M (n+1) 1 0+p*M (n+1) 0 0+0=_; rw [ih.1,zz,pow_succ]; push_cast; ring
      · change r*M (n+1) 0 1+0+q*M (n+1) 0 0=_; rw [ih.2,zz,pow_succ]; push_cast; ring
  have joint n : M (n+2) 1 1=(n+2:ℝ)*(n+1)*p*q*r^n := by
    induction n with
    | zero => simp [M,mass]; ring
    | succ n ih =>
      change r*M (n+2) 1 1+p*M ((n+1)+1) 0 1+q*M ((n+1)+1) 1 0=_
      rw [ih,(singles (n+1)).2,(singles (n+1)).1,pow_succ]; push_cast; ring
  exact ⟨zz _,(singles _).1,(singles _).2,joint _⟩

/-- **Fixed-size cross risk for estimating omitted mass.** Take $N=k+2$ independent
draws and estimate each unseen atom contribution by $1/N$ if it was seen once and zero
otherwise. For distinct atoms of masses $p,q$ the mean product of their two signed errors
is $pq(1-p-q)^k((p+q)^2-1/N)$. When the prefactor is positive the sign is determined by
comparing $N(p+q)^2$ with one. The diagonal mean square is also given. Summing the diagonal
and ordered cross terms therefore needs no independent-count assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, iid finite oracle samples, p. 24; §3.5.4, sample second moments, pp. 68–69. Vadhan uses
second moments of sums of sampled observations. The fixed-count omitted-mass error and its
pair-interaction threshold are proved here. -/
theorem terms (p q : ℝ) (k : ℕ) :
    let N : ℝ := k+2; let r := 1-p-q; let M := mass p q (k+2)
    let cross := M 1 1/N^2-q*M 1 0/N-p*M 0 1/N+p*q*M 0 0
    let diag := mass p 0 (k+2) 1 0/N^2+p^2*mass p 0 (k+2) 0 0
    cross=p*q*r^k*((p+q)^2-1/N) ∧ diag=p*(1-p)^(k+1)/N+p^2*(1-p)^(k+2) ∧
      (0 < p*q*r^k → ((0 < cross ↔ 1 < N*(p+q)^2) ∧ (cross=0 ↔ 1=N*(p+q)^2))) := by
  intro N r M cross diag; have pn : 0 < N := by dsimp [N]; positivity
  have c := small p q k; have s := small p q (k+1); have z := (small p q (k+2)).1
  have eq : cross=p*q*r^k*((p+q)^2-1/N) := by
    dsimp only [cross,M]; rw [c.2.2.2,s.2.1,s.2.2.1,z]; dsimp [r,N]; push_cast
    rw [pow_succ (1-p-q) (k+1),pow_succ (1-p-q) k]; field_simp [show (k:ℝ)+2≠0 by positivity]; ring
  refine ⟨eq,?_,?_⟩
  · dsimp only [diag]; rw [(small p 0 (k+1)).2.1,(small p 0 (k+2)).1]; dsimp [N]; push_cast
    simp only [sub_zero]; field_simp [show (k:ℝ)+2≠0 by positivity]; ring
  · intro pos; rw [eq]; constructor
    · rw [mul_pos_iff_of_pos_left pos,sub_pos,div_lt_iff₀ pn,mul_comm N]
    · rw [mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,eq_div_iff pn.ne',mul_comm N,eq_comm]

end MathlibExt.Probability.FixedCountOmissionCrossRisk
