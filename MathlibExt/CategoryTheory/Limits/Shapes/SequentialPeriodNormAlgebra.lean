/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
meta import Mathlib.Tactic

/-!
# Geometric block sums for actual positive-period refinement

In any ring \(A\), the geometric norm \(N_{d,k}(x)=\sum_{j<k}x^{dj}\) satisfies
\[
N_{d,k}(x)(1-x^d)=1-x^{dk}.
\]
For an \(A\)-module and an actual period-\(d\) word \(w\), splitting a length
\(dk\) weighted sum into its original blocks gives the norm action on the
original length-\(d\) sum. The ring is not assumed commutative.

These statements retain the actual finite sums and powers. They do not assume
a relation factorization or a comparison square as input.

Source: derived here.
-/

@[expose] public noncomputable section

open Finset

universe uA uW

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

/-- **The actual geometric period norm in a ring.** For any ring \(A\),
\(x\in A\), and \(d,k\in\mathbb N\), define
\[
N_{d,k}(x)=\sum_{j<k}x^{dj}.
\]
No positivity or commutativity is needed to define the finite sum.

Source: derived here. -/
def ringNorm {A : Type uA} [Ring A] (x : A) (d k : ℕ) : A :=
  ∑ j ∈ Finset.range k, x ^ (d * j)

/-- **The zero-block geometric norm.** For any ring \(A\), \(x\in A\), and
\(d\in\mathbb N\),
\[
N_{d,0}(x)=0.
\]

Source: derived here. -/
@[simp]
theorem ringNorm_zero {A : Type uA} [Ring A] (x : A) (d : ℕ) : ringNorm x d 0 = 0 := by
  simp [ringNorm]

/-- **The one-block geometric norm.** For any ring \(A\), \(x\in A\), and
\(d\in\mathbb N\),
\[
N_{d,1}(x)=1.
\]

Source: derived here. -/
@[simp]
theorem ringNorm_one {A : Type uA} [Ring A] (x : A) (d : ℕ) : ringNorm x d 1 = 1 := by
  simp [ringNorm]

/-- **The actual geometric norm recurrence.** For any ring \(A\),
\(x\in A\), and \(d,k\in\mathbb N\),
\[
N_{d,k+1}(x)=N_{d,k}(x)+x^{dk}.
\]

Source: derived here. -/
theorem ringNorm_succ {A : Type uA} [Ring A] (x : A) (d k : ℕ) :
    ringNorm x d (k + 1) = ringNorm x d k + x ^ (d * k) := by
  simp only [ringNorm, Finset.sum_range_succ]

/-- **The right geometric factor identity without commutativity.**
For any ring \(A\), \(x\in A\), and \(d,k\in\mathbb N\),
\[
N_{d,k}(x)(1-x^d)=1-x^{dk}.
\]
The induction uses the actual block recurrence and powers of the same element.

Source: derived here. -/
theorem ringNorm_mul_one_sub {A : Type uA} [Ring A] (x : A) (d k : ℕ) :
    ringNorm x d k * (1 - x ^ d) = 1 - x ^ (d * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ringNorm_succ, add_mul, ih, mul_sub, mul_one, ← pow_add, Nat.mul_succ]
      abel

/-- **Geometric norms commute with powers of the same element.**
For any ring \(A\), \(x\in A\), and \(d,k,n\in\mathbb N\),
\[
N_{d,k}(x)x^n=x^nN_{d,k}(x).
\]
This does not assume that arbitrary elements of \(A\) commute.

Source: derived here. -/
theorem ringNorm_commute_pow {A : Type uA} [Ring A] (x : A) (d k n : ℕ) :
    ringNorm x d k * x ^ n = x ^ n * ringNorm x d k := by
  simp only [ringNorm, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact ((Commute.refl x).pow_pow (d * j) n).eq

private theorem periodic_shift_mul {W : Type uW} (w : ℕ → W) (d : ℕ)
    (hw : ∀ n, w (n + d) = w n) (k n : ℕ) : w (n + d * k) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hw, ih]

/-- **The actual repeated-period weighted block sum.** Let \(A\) be a ring,
\(W\) an additive \(A\)-module, \(x\in A\), and \(w:\mathbb N\to W\) have
actual period \(d\). For every number of blocks \(k\),
\[
\sum_{i<dk}x^iw_i=N_{d,k}(x)\cdot\left(\sum_{i<d}x^iw_i\right).
\]
The module and ring universes are independent. The word-period equality is an
input hypothesis; no weighted-sum factorization is assumed.

Source: derived here. -/
theorem repeated_weighted_sum {A : Type uA} [Ring A]
    {W : Type uW} [AddCommGroup W] [Module A W]
    (x : A) (w : ℕ → W) (d : ℕ) (hw : ∀ n, w (n + d) = w n) (k : ℕ) :
    (∑ i ∈ Finset.range (d * k), x ^ i • w i) =
      ringNorm x d k • (∑ i ∈ Finset.range d, x ^ i • w i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, ringNorm_succ, add_smul]
      congr 1
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add, mul_smul]
      rw [Nat.add_comm (d * k) i, periodic_shift_mul w d hw k i]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
