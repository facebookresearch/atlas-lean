/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Additive drift for finite Markov chains

Let `P` be a stochastic matrix on a finite state space `X` (`P ∈ Matrix.rowStochastic ℝ X`) and
`A` a set of states. The probability that the chain started at `x` lies outside `A` at each of
the times `0, 1, …, t` satisfies the first-step recursion

`s_0(x) = 1` for `x ∉ A`, `s_{t+1}(x) = ∑_y P(x, y) s_t(y)` for `x ∉ A`, and `s_t(x) = 0` for
`x ∈ A`,

which `Matrix.hittingSurvival P A t x` takes as its definition. The hitting time `T_A`, the first
time at which the chain is in `A`, exceeds `t` exactly when the chain lies outside `A` at the
times `0, …, t`, so by the tail-sum formula its expectation is
`E_x[T_A] = ∑_{t ≥ 0} s_t(x) ∈ [0, ∞]` (`Matrix.expectedHittingTime P A x`).

## Main results

* `Matrix.expectedHittingTime_le_of_drift`: the **additive drift theorem**. If `g ≥ 0` and the
  one-step mean of `g` falls by at least `c > 0` outside `A`, that is
  `∑_y P(x, y) g(y) ≤ g(x) - c` for every `x ∉ A`, then `E_x[T_A] ≤ g(x) / c` for every `x`.
* `Matrix.expectedHittingTime_lt_top_of_drift`: under the same hypotheses `E_x[T_A] < ∞`.
* `Matrix.sum_range_succ_hittingSurvival`: the partial sums `h_n(x) = ∑_{t < n} s_t(x)` satisfy
  `h_{n+1}(x) = 1 + ∑_y P(x, y) h_n(y)` for `x ∉ A`, the first-step equation of `E_x[T_A]`.
* `Matrix.hittingSurvival_nonneg`, `Matrix.hittingSurvival_le_one`,
  `Matrix.expectedHittingTime_of_mem`.

## Implementation notes

The drift theorem and the nonnegativity of `s_t` need only nonnegative entries of `P`; the bound
`s_t ≤ 1` needs `P` stochastic. The expectation is an extended nonnegative real, so a chain that
never reaches `A` has `E_x[T_A] = ∞` rather than a junk value. The proof bounds every partial
sum: `h_0 = 0`, and if `h_n ≤ g / c` then `h_{n+1}(x) = 1 + ∑_y P(x, y) h_n(y) ≤
1 + (g(x) - c) / c = g(x) / c` outside `A`, while `h_{n+1} = 0` on `A`.

## References

* J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on
  correlated landscapes*, Genetics 205 (2017) 803–825, Appendix C, Theorem 4 (additive drift,
  which the paper attributes to He and Yao (2001) and states in the form of Lehre and Witt
  (2013), Theorem 1).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Matrix

variable {X : Type*} [Fintype X]

open Classical in
/-- **First-step recursion outside a set.** For a matrix `P : Matrix X X ℝ`, a set $A$ of
states and `t : ℕ`, $\mathrm{hittingSurvival}\,P\,A\,t\,x$ is $0$ for $x \in A$, and for
$x \notin A$ it is $\mathrm{hittingSurvival}\,P\,A\,0\,x = 1$ and
$\mathrm{hittingSurvival}\,P\,A\,(t+1)\,x = \sum_y P(x, y)\,\mathrm{hittingSurvival}\,P\,A\,t\,y$.

Source: introduced here, for the first hitting time of the additive drift theorem of
J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on
correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which is stated
there for a stochastic process on a bounded set of nonnegative reals and its first hitting time
of $0$. -/
noncomputable def hittingSurvival (P : Matrix X X ℝ) (A : Set X) : ℕ → X → ℝ
  | 0, x => if x ∈ A then 0 else 1
  | t + 1, x => if x ∈ A then 0 else ∑ y, P x y * hittingSurvival P A t y

/-- **Tail sum of the recursion outside a set.** For a matrix `P : Matrix X X ℝ`, a set $A$ of
states and a state $x$,
$\mathrm{expectedHittingTime}\,P\,A\,x = \sum_{t \ge 0} \mathrm{hittingSurvival}\,P\,A\,t\,x$, a
sum in $[0, \infty]$ with each term replaced by its positive part.

Source: introduced here, for the expected first hitting time $E(T_0 \mid X_0)$ of the additive drift
theorem of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive
walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which is
stated there for a stochastic process on a bounded set of nonnegative reals and its first
hitting time of $0$. -/
noncomputable def expectedHittingTime (P : Matrix X X ℝ) (A : Set X) (x : X) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal (hittingSurvival P A t x)

variable {P : Matrix X X ℝ} {A : Set X}

/-- **The recursion at time zero.** For a matrix $P$, a set $A$ and $x \notin A$,
$\mathrm{hittingSurvival}\,P\,A\,0\,x = 1$.

Source: derived here, from the definition of `hittingSurvival`. -/
theorem hittingSurvival_zero_of_notMem {x : X} (hx : x ∉ A) : hittingSurvival P A 0 x = 1 := by
  classical
  simp [hittingSurvival, hx]

/-- **The recursion step.** For a matrix $P$, a set $A$, $x \notin A$ and $t \in \mathbb{N}$,
$\mathrm{hittingSurvival}\,P\,A\,(t+1)\,x = \sum_y P(x, y)\,\mathrm{hittingSurvival}\,P\,A\,t\,y$.

Source: derived here, from the definition of `hittingSurvival`. -/
theorem hittingSurvival_succ_of_notMem {x : X} (hx : x ∉ A) (t : ℕ) :
    hittingSurvival P A (t + 1) x = ∑ y, P x y * hittingSurvival P A t y := by
  classical
  simp [hittingSurvival, hx]

/-- **The recursion vanishes on the set.** For a matrix $P$, a set $A$ and $x \in A$,
$\mathrm{hittingSurvival}\,P\,A\,t\,x = 0$ for every $t$.

Source: derived here, from the definition of `hittingSurvival`. -/
theorem hittingSurvival_of_mem {x : X} (hx : x ∈ A) (t : ℕ) : hittingSurvival P A t x = 0 := by
  classical
  cases t <;> simp [hittingSurvival, hx]

/-- **The recursion is nonnegative for a nonnegative matrix.** For a matrix $P$ with nonnegative
entries and a set $A$, $0 \le \mathrm{hittingSurvival}\,P\,A\,t\,x$ for every $t$ and $x$.

Source: derived here, by induction on `t`. -/
theorem hittingSurvival_nonneg (hP : ∀ x y, 0 ≤ P x y) (t : ℕ) (x : X) :
    0 ≤ hittingSurvival P A t x := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · rw [hittingSurvival_of_mem hx]
    · rw [hittingSurvival_zero_of_notMem hx]
      exact zero_le_one
  | succ t ih =>
    by_cases hx : x ∈ A
    · rw [hittingSurvival_of_mem hx]
    · rw [hittingSurvival_succ_of_notMem hx]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hP x y) (ih y)

/-- **The recursion is at most one for a stochastic matrix.** For a stochastic matrix $P$ and a
set $A$, $\mathrm{hittingSurvival}\,P\,A\,t\,x \le 1$ for every $t$ and $x$.

Source: derived here, by induction on `t`. -/
theorem hittingSurvival_le_one [DecidableEq X] (hP : P ∈ rowStochastic ℝ X) (t : ℕ) (x : X) :
    hittingSurvival P A t x ≤ 1 := by
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y => nonneg_of_mem_rowStochastic hP
  induction t generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · rw [hittingSurvival_of_mem hx]
      exact zero_le_one
    · rw [hittingSurvival_zero_of_notMem hx]
  | succ t ih =>
    by_cases hx : x ∈ A
    · rw [hittingSurvival_of_mem hx]
      exact zero_le_one
    · rw [hittingSurvival_succ_of_notMem hx]
      calc ∑ y, P x y * hittingSurvival P A t y ≤ ∑ y, P x y * 1 :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP0 x y)
        _ = 1 := by
            simp only [mul_one]
            exact (mem_rowStochastic_iff_sum.1 hP).2 x

/-- **The tail sum vanishes on the set.** For a matrix $P$, a set $A$ and $x \in A$,
$\mathrm{expectedHittingTime}\,P\,A\,x = 0$.

Source: derived here, from the definitions. -/
theorem expectedHittingTime_of_mem {x : X} (hx : x ∈ A) : expectedHittingTime P A x = 0 := by
  simp [expectedHittingTime, hittingSurvival_of_mem hx]

/-- **First-step equation of the partial sums.** For a matrix $P$, a set $A$, $x \notin A$ and
$n \in \mathbb{N}$, the partial sums of $t \mapsto \mathrm{hittingSurvival}\,P\,A\,t\,x$ satisfy

$$\sum_{t < n+1} \mathrm{hittingSurvival}\,P\,A\,t\,x = 1 + \sum_y P(x, y) \sum_{t < n}
\mathrm{hittingSurvival}\,P\,A\,t\,y.$$

Source: derived here, from the recursion defining `hittingSurvival`. -/
theorem sum_range_succ_hittingSurvival {x : X} (hx : x ∉ A) (n : ℕ) :
    ∑ t ∈ range (n + 1), hittingSurvival P A t x =
      1 + ∑ y, P x y * ∑ t ∈ range n, hittingSurvival P A t y := by
  rw [Finset.sum_range_succ', hittingSurvival_zero_of_notMem hx, add_comm]
  congr 1
  simp_rw [hittingSurvival_succ_of_notMem hx, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Partial sums under a drift condition.** Let $P$ have nonnegative entries, $A$ be a set of
states, $g : X \to \mathbb{R}$ be nonnegative and $c > 0$ with
$\sum_y P(x, y)\, g(y) \le g(x) - c$ for every $x \notin A$. Then
$\sum_{t < n} \mathrm{hittingSurvival}\,P\,A\,t\,x \le g(x)/c$ for every $n$ and $x$.

Source: derived here, by induction on `n`, as the main step of the additive drift theorem of
J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on
correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4), which the paper
cites from Lehre and Witt (2013), where it is proved by optional stopping. -/
theorem sum_range_hittingSurvival_le_of_drift (hP : ∀ x y, 0 ≤ P x y) {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 < c) (hdrift : ∀ x ∉ A, ∑ y, P x y * g y ≤ g x - c)
    (n : ℕ) (x : X) : ∑ t ∈ range n, hittingSurvival P A t x ≤ g x / c := by
  induction n generalizing x with
  | zero => simpa using div_nonneg (hg x) hc.le
  | succ n ih =>
    by_cases hx : x ∈ A
    · simp only [hittingSurvival_of_mem hx, Finset.sum_const_zero]
      exact div_nonneg (hg x) hc.le
    · rw [sum_range_succ_hittingSurvival hx]
      have hle : ∑ y, P x y * ∑ t ∈ range n, hittingSurvival P A t y ≤ ∑ y, P x y * (g y / c) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hP x y)
      have hsum : ∑ y, P x y * (g y / c) = (∑ y, P x y * g y) / c := by
        rw [Finset.sum_div]
        simp_rw [mul_div_assoc]
      have hdiv : (∑ y, P x y * g y) / c ≤ (g x - c) / c :=
        div_le_div_of_nonneg_right (hdrift x hx) hc.le
      have hone : 1 + (g x - c) / c = g x / c := by
        field_simp
        ring
      linarith

/-- **Additive drift theorem.** Let $P$ be a matrix with nonnegative entries on a finite state
space, $A$ a set of states, $g : X \to \mathbb{R}$ nonnegative and $c > 0$, and suppose the
one-step mean of $g$ falls by at least $c$ outside $A$:

$$\sum_y P(x, y)\, g(y) \le g(x) - c \quad \text{for every } x \notin A.$$

Then, for every state $x$,

$$\mathrm{expectedHittingTime}\,P\,A\,x \le g(x)/c,$$

which for a stochastic matrix bounds the expected hitting time of $A$ from $x$.

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix C, Theorem 4: for a process $(X_t)$
on a bounded set of nonnegative reals with $E(T_0 \mid X_0) < \infty$, if
$E(X_t - X_{t+1} \mid X_0, \dots, X_t;\ X_t > 0) \ge \delta_u$ then
$E(T_0 \mid X_0) \le X_0/\delta_u$, where $T_0$ is the first hitting time of $0$; the paper
attributes the theorem to He and Yao (2001) and states it in the form of Lehre and Witt (2013),
Theorem 1); derived here: the form for a finite Markov chain, a set $A$ and a nonnegative potential
$g$, without assuming the expectation finite. -/
theorem expectedHittingTime_le_of_drift (hP : ∀ x y, 0 ≤ P x y) {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 < c) (hdrift : ∀ x ∉ A, ∑ y, P x y * g y ≤ g x - c)
    (x : X) : expectedHittingTime P A x ≤ ENNReal.ofReal (g x / c) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hittingSurvival_nonneg hP t x]
  exact ENNReal.ofReal_le_ofReal (sum_range_hittingSurvival_le_of_drift hP hg hc hdrift n x)

/-- **Finiteness of the tail sum under drift.** Under the hypotheses of
`expectedHittingTime_le_of_drift`, $\mathrm{expectedHittingTime}\,P\,A\,x < \infty$ for every state
$x$.

Source: derived here, from `expectedHittingTime_le_of_drift`. -/
theorem expectedHittingTime_lt_top_of_drift (hP : ∀ x y, 0 ≤ P x y) {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 < c) (hdrift : ∀ x ∉ A, ∑ y, P x y * g y ≤ g x - c)
    (x : X) : expectedHittingTime P A x < ∞ :=
  (expectedHittingTime_le_of_drift hP hg hc hdrift x).trans_lt ENNReal.ofReal_lt_top

end Matrix
