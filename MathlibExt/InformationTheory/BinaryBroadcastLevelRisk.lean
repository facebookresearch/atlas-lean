/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

-- Motivation: on a binary broadcast tree with edge correlation `r` (so `0 < |r| ≤ 1`) and a fair
-- root sign, two leaves at tree distance `d` have spin correlation `r ^ d`, which is the kernel `K`
-- below on leaf addresses; the sum is then the second moment of the mean leaf spin at depth `n`
-- normalized by `r ^ n`. This interpretation is not part of the theorem, which holds for every
-- nonzero real `r`.
/-- **Normalized ordered pair sum of a recursive kernel on Boolean strings.**
Let $r$ be a nonzero real number and let $K_n(x,y)$ be real numbers, for $n\ge0$ and $x,y$
Boolean strings of length $n$, such that $K_0=1$ and, for strings of length $n+1$,
$K_{n+1}(x,y)=K_n(x',y')$ if $x$ and $y$ have the same first entry, where $x',y'$ are $x,y$ with
the first entry removed, and $K_{n+1}(x,y)=r^{2(n+1)}$ otherwise. Then for every $n$, with
$a=1/(2r^2)$,
$$\frac{1}{(2r)^{2n}}\sum_{x}\sum_{y}K_n(x,y)=a^n+\frac12\sum_{j<n}a^j,$$
the sum running over all ordered pairs of strings of length $n$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.22, p. 670, asks for reconstruction on a regular tree with
binary symmetric edge channels. The finite-depth pair sum for binary branching is computed
here, rather than the exercise's channel comparison.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_broadcast_level_risk (r : ℝ) (hr : r ≠ 0)
    (K : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hleaf : ∀ x y, K 0 x y = 1)
    (hfork : ∀ n x y, K (n + 1) x y = if x 0 = y 0 then K n (Fin.tail x) (Fin.tail y)
      else r ^ (2 * (n + 1))) (n : ℕ) :
    let a := 1 / (2*r^2)
    (∑ x, ∑ y, K n x y) / ((2*r)^(2*n)) = a^n + (∑ j ∈ range n, a^j)/2 := by
  intro a
  have step k : (∑ x, ∑ y, K (k+1) x y) =
      2*(∑ x, ∑ y, K k x y) + 2*(2:ℝ)^(2*k)*r^(2*(k+1)) := by
    have split (f : (Fin (k+1) → Bool) → ℝ) : ∑ x, f x =
        (∑ t : Fin k → Bool, f (Fin.cons true t)) + ∑ t : Fin k → Bool, f (Fin.cons false t) := by
      rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f,Fintype.sum_prod_type]
      simp [Fin.consEquiv_apply]
    rw [split]; simp_rw [split (fun y => K _ _ y), hfork]
    simp only [Fin.cons_zero,Fin.tail_cons,ite_true, Bool.true_eq_false, Bool.false_eq_true,
      ite_false, sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul]; ring
  induction n with
  | zero => simp [hleaf]
  | succ n ih =>
    have nz : (2*r)^(2*n) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hr)
    have e : (2*r)^(2*(n+1)) = (2*r)^(2*n)*(2*r)^2 := by rw [Nat.mul_succ,pow_add]
    have f : (2:ℝ)^(2*n)*r^(2*(n+1)) = (2*r)^(2*n)*r^2 := by
      rw [mul_pow,Nat.mul_succ,pow_add]; ring
    rw [step,show 2*(2:ℝ)^(2*n)*r^(2*(n+1)) = 2*((2*r)^(2*n)*r^2) by rw [mul_assoc,f],e]
    have inner : (2*(∑ x, ∑ y, K n x y)+2*((2*r)^(2*n)*r^2)) /
        ((2*r)^(2*n)*(2*r)^2) = a*((∑ x, ∑ y, K n x y)/(2*r)^(2*n))+1/2 := by
      dsimp only [a]; field_simp [nz,hr]
    rw [inner,ih,pow_succ,sum_range_succ]
    have geom := geom_sum_mul a n
    nlinarith only [geom]

end InformationTheory
