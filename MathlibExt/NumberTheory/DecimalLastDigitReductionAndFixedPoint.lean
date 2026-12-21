/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Deleting the units digit for a modular divisibility test -/

namespace MetaMathlibExt

/-- **Last-digit divisibility reduction, size bound, and two explicit recursions.**
For integers $b$ and $n$, write $n=10q+r$ with $0\le r\le9$ and define the step
$T_b(n)=q+br$, an integer that may be negative. First, for integers $m>0$, $n\ge0$ and $b$
with $10b\equiv1\pmod m$, $m$ divides $n$ if and only if $m$ divides $T_b(n)$; the conditions
$m>0$ and $n\ge0$ only fix the decimal reading of $n$. Second, for integers $m>0$, $b$ with
$|b|<m$, and $n\ge10m$, we have $|T_b(n)|<n$; this bound needs no congruence on $b$. Third, with
$b=-2$ (for $m=7$) the steps are $11382\to1134\to105\to0$; with $b=4$ (for $m=13$),
$351\to39$, then $T_4(39)=39$, and $28\to34\to19\to37\to31\to7$, so small inputs need not
decrease.

Source: K. Conrad, [*A “universal” divisibility test*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/universaldivtest.pdf),
Theorem 1, pp. 1, 3, Examples 2–3, pp. 1–2, and Remark 5, p. 4.
The explicit normalized size bound is derived here. -/
public theorem decimal_last_digit_reduction_and_fixed_point :
    let T (b n : ℤ) := n / 10 + b * (n % 10)
    (∀ (m b n : ℤ), 0 < m → 0 ≤ n → 10 * b ≡ 1 [ZMOD m] → (m ∣ n ↔ m ∣ T b n)) ∧
    (∀ (m b n : ℤ), 0 < m → |b| < m → 10 * m ≤ n → |T b n| < n) ∧
    T (-2) 11382 = 1134 ∧ T (-2) 1134 = 105 ∧ T (-2) 105 = 0 ∧
    T 4 351 = 39 ∧ T 4 39 = 39 ∧ T 4 28 = 34 ∧ T 4 34 = 19 ∧
    T 4 19 = 37 ∧ T 4 37 = 31 ∧ T 4 31 = 7 := by
  dsimp only
  refine ⟨?_,?_,by decide +kernel⟩
  · intro m b n _ _ h
    let q := n/10; let r := n%10
    have E : n=10*q+r := by dsimp [q,r]; omega
    have h₁ : b*n ≡ q+b*r [ZMOD m] := by
      calc b*n = (10*b)*q+b*r := by rw [E]; ring
           _ ≡ 1*q+b*r [ZMOD m] := (h.mul_right q).add_right _
           _ = q+b*r := by ring
    have h₂ : 10*(q+b*r) ≡ n [ZMOD m] := by
      calc 10*(q+b*r)=10*q+(10*b)*r := by ring
           _ ≡ 10*q+1*r [ZMOD m] := (h.mul_right r).add_left _
           _ = n := by rw [one_mul,E]
    constructor
    · intro D; exact h₁.dvd_iff.mp (dvd_mul_of_dvd_right D _)
    · intro D; exact h₂.dvd_iff.mp (dvd_mul_of_dvd_right D _)
  · intro m b n M B N
    have nn : 0≤n/10 := by omega
    have rn : 0≤n%10 := by omega
    have ru : n%10≤9 := by omega
    calc |n/10+b*(n%10)| ≤ |n/10| + |b*(n%10)| := abs_add_le ..
         _ = n/10+|b| * (n%10) := by rw [abs_of_nonneg nn,abs_mul,abs_of_nonneg rn]
         _ ≤ n/10+|b| * 9 := by gcongr
         _ < n := by omega

end MetaMathlibExt
