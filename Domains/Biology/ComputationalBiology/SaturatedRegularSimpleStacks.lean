/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Saturated regular simple stacks

A diagram on the vertex set $[n] = \{1, \dots, n\}$ is a set of arcs $(i, j)$ with
$1 \le i < j \le n$. Following Guo, Jin, Sun and Weng (2021), a *stack* is a noncrossing diagram,
it is *$m$-regular* when every arc has length $j - i \ge m$, and *simple* when every vertex has
degree at most $1$; an RNA secondary structure is a 2-regular simple stack. An *extended*
$m$-regular simple stack lets the two terminal vertices $1$ and $n$ have degree up to $2$. A
structure is *saturated* when no arc of $[n]$ can be added to it without leaving the class, and
a 2-regular simple stack is *$k$-saturated* when it is saturated and has exactly $k$ fewer arcs
than the largest 2-regular simple stacks on $[n]$.

Arcs are pairs of natural numbers and diagrams are finite sets of them, so every count here is
the cardinality of a filtered power set of `arcs n` and can be evaluated by `decide` for small
`n`. The coefficient formula of Guo et al. is stated with multivariate power series over `ℚ` in
`x = X 0` and `y = X 1`.

## Main definitions

* `arcs`, `IsNoncrossing`, `degree`: arcs on $[n]$, noncrossing sets of arcs, vertex degrees.
* `IsRegularSimpleStack`, `IsExtendedRegularSimpleStack`, `IsSaturated`: the classes of stacks
  and saturation in a class.
* `saturatedCount m n k`: the number $R_s(n, k; m)$ of saturated $m$-regular simple stacks on
  $[n]$ with $k$ arcs; `maxArcs m n`: the largest number of arcs of an $m$-regular simple stack
  on $[n]$; `kSaturatedCount k n`: the number $LO_k(n)$ of $k$-saturated 2-regular simple stacks
  on $[n]$; `extendedSaturatedCount n k`: the number $ELO(n, k)$ of saturated extended 2-regular
  simple stacks on $[n]$ with $k$ arcs.
* `stackNumerator`, `stackSeries`, `saturatedFormula`: the coefficient formula of Guo et al. for
  $R_s(n, k; m)$; `saturatedFormulaTwo`: its binomial form for $m = 2$; `extendedP1`, ...,
  `extendedP4`, `extendedFormula`: the formula of Guo et al. for $ELO(n, k)$; `intChoose`: the
  binomial coefficient with an integer lower index.

## Main results

* `eq_empty_of_le`, `saturatedCount_zero_of_le`, `saturatedCount_succ_of_le`: for $n \le m$
  the empty diagram is the only $m$-regular simple stack on $[n]$, so $R_s(n, 0; m) = 1$ and
  $R_s(n, k; m) = 0$ for $k \ge 1$.
* `saturatedFormula_eq_zero`: for $n + 2 \le m$ the coefficient formula is $0$ for every $k$.
* `card_le_of_isRegularSimpleStack`: a nonempty $m$-regular simple stack `D` on $[n]$ satisfies
  $2|D| + (m - 1) \le n$.
* `maxArcs_eq`: for $m \ge 1$, the largest number of arcs of an $m$-regular simple stack on $[n]$
  is $\lfloor (n + 1 - m) / 2 \rfloor$.
* `kSaturatedCount_eq`, `kSaturatedCount_eq_zero`: for every $n$ and $k$ with
  $k \le \lfloor (n - 1) / 2 \rfloor$ (computed in `ℕ`, so $0$ at $n = 0$),
  $LO_k(n) = R_s(n, \lfloor (n - 1)/2 \rfloor - k; 2)$, and $LO_k(n) = 0$ for larger $k$.
* `kSaturatedCount_small`: $LO_0(0) = 1$ and $LO_1(n) = 0$ for $n \le 4$.

The coefficient formula for $R_s(n, k; m)$, its binomial form for $m = 2$, the closed forms of
$LO_0$ and $LO_1$, and the formula for $ELO(n, k)$ are recorded in
`WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted`.

## References

* Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
  2-regular simple stacks*, arXiv:2112.13087 (2021), Section 1, Theorem 1 and equation (1.3),
  Section 3 (Theorem 2 and equation (3.2), Corollary 1 and equation (3.4), equation (3.6)).
* P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol. 13(9)
  (2006), 1640–1657.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open MvPowerSeries

/-- **Arcs on a vertex set.** The arcs on $[n] = \{1, \dots, n\}$ are the pairs $(i, j)$ with
$1 \le i < j \le n$.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), Section 1. -/
def arcs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun a => a.1 < a.2

/-- **Noncrossing set of arcs.** A finite set `D` of arcs is noncrossing when no two arcs
$(i, j), (k, l) \in D$ satisfy $i < k < j < l$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (crossings and stacks). -/
def IsNoncrossing (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)

/-- **Degree of a vertex in a set of arcs.** The degree of `v` in `D` is the number of arcs of
`D` that have `v` as an endpoint.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1. -/
def degree (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (D.filter fun a => a.1 = v ∨ a.2 = v).card

/-- **Regular simple stack.** For `m n : ℕ`, an $m$-regular simple stack on $[n]$ is a set `D`
of arcs on $[n]$ that is noncrossing, whose arcs $(i, j)$ all have length $j - i \ge m$, and in
which every vertex of $[n]$ has degree at most $1$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1. -/
def IsRegularSimpleStack (m n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ arcs n ∧ IsNoncrossing D ∧ (∀ a ∈ D, m ≤ a.2 - a.1) ∧
    ∀ v ∈ Finset.Icc 1 n, degree D v ≤ 1

/-- **Extended regular simple stack.** For `m n : ℕ`, an extended $m$-regular simple stack on
$[n]$ is a set `D` of arcs on $[n]$ that is noncrossing, whose arcs $(i, j)$ all have length
$j - i \ge m$, in which the terminal vertices $1$ and $n$ have degree at most $2$ and every other
vertex of $[n]$ has degree at most $1$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1. -/
def IsExtendedRegularSimpleStack (m n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ arcs n ∧ IsNoncrossing D ∧ (∀ a ∈ D, m ≤ a.2 - a.1) ∧
    ∀ v ∈ Finset.Icc 1 n, degree D v ≤ if v = 1 ∨ v = n then 2 else 1

/-- **Saturated structure in a class.** For a predicate `P` on finite sets of arcs and `n : ℕ`,
a set `D` is saturated in `P` when `P D` holds and `P (insert a D)` fails for every arc `a` on
$[n]$ that is not in `D`.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (after Zuker 1986). -/
def IsSaturated (P : Finset (ℕ × ℕ) → Prop) (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  P D ∧ ∀ a ∈ arcs n, a ∉ D → ¬ P (insert a D)

instance (D : Finset (ℕ × ℕ)) : Decidable (IsNoncrossing D) :=
  inferInstanceAs (Decidable (∀ a ∈ D, ∀ b ∈ D, ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)))

instance (m n : ℕ) : DecidablePred (IsRegularSimpleStack m n) := fun D =>
  inferInstanceAs (Decidable (D ⊆ arcs n ∧ IsNoncrossing D ∧ (∀ a ∈ D, m ≤ a.2 - a.1) ∧
    ∀ v ∈ Finset.Icc 1 n, degree D v ≤ 1))

instance (m n : ℕ) : DecidablePred (IsExtendedRegularSimpleStack m n) := fun D =>
  inferInstanceAs (Decidable (D ⊆ arcs n ∧ IsNoncrossing D ∧ (∀ a ∈ D, m ≤ a.2 - a.1) ∧
    ∀ v ∈ Finset.Icc 1 n, degree D v ≤ if v = 1 ∨ v = n then 2 else 1))

instance (P : Finset (ℕ × ℕ) → Prop) [DecidablePred P] (n : ℕ) :
    DecidablePred (IsSaturated P n) := fun D =>
  inferInstanceAs (Decidable (P D ∧ ∀ a ∈ arcs n, a ∉ D → ¬ P (insert a D)))

/-- **Number of saturated regular simple stacks.** `saturatedCount m n k` is the number
$R_s(n, k; m)$ of saturated $m$-regular simple stacks on $[n]$ with exactly $k$ arcs.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3. -/
def saturatedCount (m n k : ℕ) : ℕ :=
  ((arcs n).powerset.filter fun D =>
    IsSaturated (IsRegularSimpleStack m n) n D ∧ D.card = k).card

/-- **Largest number of arcs of a regular simple stack.** `maxArcs m n` is the largest number of
arcs of an $m$-regular simple stack on $[n]$, the maximum over all of them of their number of
arcs.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (optimal structures in the
Nussinov–Jacobson energy model). -/
def maxArcs (m n : ℕ) : ℕ :=
  ((arcs n).powerset.filter (IsRegularSimpleStack m n)).sup Finset.card

/-- **Number of `k`-saturated 2-regular simple stacks.** `kSaturatedCount k n` is the number
$LO_k(n)$ of 2-regular simple stacks on $[n]$ that are saturated and have exactly $k$ fewer arcs
than `maxArcs 2 n`.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 and Section 3 (after Clote
2006). -/
def kSaturatedCount (k n : ℕ) : ℕ :=
  ((arcs n).powerset.filter fun D =>
    IsSaturated (IsRegularSimpleStack 2 n) n D ∧ D.card + k = maxArcs 2 n).card

/-- **Number of saturated extended 2-regular simple stacks.** `extendedSaturatedCount n k` is the
number $ELO(n, k)$ of saturated extended 2-regular simple stacks on $[n]$ with exactly $k$ arcs.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1. -/
def extendedSaturatedCount (n k : ℕ) : ℕ :=
  ((arcs n).powerset.filter fun D =>
    IsSaturated (IsExtendedRegularSimpleStack 2 n) n D ∧ D.card = k).card

/-- **Numerator of the stack series.** In the power series ring over `ℚ` in $x$ = `X 0` and
$y$ = `X 1`, `stackNumerator m` is $y - y^2 + xy + x^{m-1}(1-y)^2 - x^{m+1}$. At $m = 0$ the
exponent $m - 1$ is the natural-number difference $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
noncomputable def stackNumerator (m : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  X 1 - X 1 ^ 2 + X 0 * X 1 + X 0 ^ (m - 1) * (1 - X 1) ^ 2 - X 0 ^ (m + 1)

/-- **Stack series.** `stackSeries m k` is the power series

$$\frac{\bigl(y - y^2 + xy + x^{m-1}(1-y)^2 - x^{m+1}\bigr)^{k+1}}
{(k+1)(1-x)^{k+1}(1-y)^{2(k+1)}}$$

in $x$ = `X 0` and $y$ = `X 1` over `ℚ`, the quotient being the product with the power-series
inverse `⁻¹` of the denominator.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
noncomputable def stackSeries (m k : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  stackNumerator m ^ (k + 1) *
    (C (k + 1 : ℚ) * (1 - X 0) ^ (k + 1) * (1 - X 1) ^ (2 * (k + 1)))⁻¹

/-- **Coefficient formula for saturated regular simple stacks.** `saturatedFormula m n k` is the
coefficient $[x^{n-2k} y^k]$ of `stackSeries m k`. When $2k > n$ the exponent $n - 2k$ is
negative and the value is $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
noncomputable def saturatedFormula (m n k : ℕ) : ℚ :=
  if 2 * k ≤ n then
    coeff (Finsupp.single 0 (n - 2 * k) + Finsupp.single 1 k) (stackSeries m k)
  else 0

/-- **Binomial coefficient with an integer lower index.** `intChoose a b` is $\binom{a}{b}$ for
an integer $b \ge 0$ and $0$ for $b < 0$.

Source: R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, 2nd ed.,
Addison-Wesley (1994), Section 5.1, equation (5.1). -/
def intChoose (a : ℕ) (b : ℤ) : ℕ :=
  if 0 ≤ b then a.choose b.toNat else 0

/-- **Binomial formula for saturated 2-regular simple stacks.** `saturatedFormulaTwo n k` is

$$\frac{1}{k+1}\sum_{t=1}^{k+1}\binom{k+1}{t}\binom{2t+k-1}{t-1}\binom{t}{n-2k-t},$$

where $\binom{t}{n-2k-t}$ is `intChoose`, so it is $0$ when $n - 2k - t < 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 1, equation (3.4). -/
def saturatedFormulaTwo (n k : ℕ) : ℚ :=
  1 / (k + 1 : ℚ) * ∑ t ∈ Finset.Icc 1 (k + 1),
    (((k + 1).choose t * (2 * t + k - 1).choose (t - 1) * intChoose t (n - 2 * k - t) : ℕ) : ℚ)

/-- **First weight of the extended stack formula.** With $(x)_r = x(x-1)\cdots(x-r+1)$ the
falling factorial (`Nat.descFactorial`), `extendedP1 k t` is

$$P_1(k,t) = \frac{2(k-t+1)}{(k+1)_3\,(k+2t)_2}\bigl(k^3 + (4t-2)k^2 + (2t^2-4t+1)k
\;-\;2t^3-4t^2+4t\bigr),$$

with Lean's convention that division by $0$ gives $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1. -/
def extendedP1 (k t : ℕ) : ℚ :=
  2 * ((k : ℚ) - t + 1) / (((k + 1).descFactorial 3 : ℚ) * ((k + 2 * t).descFactorial 2 : ℚ)) *
    ((k : ℚ) ^ 3 + (4 * (t : ℚ) - 2) * k ^ 2 + (2 * (t : ℚ) ^ 2 - 4 * t + 1) * k
      - 2 * (t : ℚ) ^ 3 - 4 * (t : ℚ) ^ 2 + 4 * t)

/-- **Second weight of the extended stack formula.** With $(x)_r$ the falling factorial
(`Nat.descFactorial`), `extendedP2 k t` is

$$P_2(k,t) = \frac{k-t+1}{(k+1)_4\,(k+2t)_2}\bigl(7k^4 + (22t-22)k^3 +
(-3t^2-49t+17)k^2 \;-\; (22t^3+13t^2-37t+2)k + 6t^4 + 44t^3 - 4t^2 - 18t\bigr),$$

with Lean's convention that division by $0$ gives $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1. -/
def extendedP2 (k t : ℕ) : ℚ :=
  ((k : ℚ) - t + 1) / (((k + 1).descFactorial 4 : ℚ) * ((k + 2 * t).descFactorial 2 : ℚ)) *
    (7 * (k : ℚ) ^ 4 + (22 * (t : ℚ) - 22) * k ^ 3 + (-3 * (t : ℚ) ^ 2 - 49 * t + 17) * k ^ 2
      - (22 * (t : ℚ) ^ 3 + 13 * (t : ℚ) ^ 2 - 37 * t + 2) * k
      + 6 * (t : ℚ) ^ 4 + 44 * (t : ℚ) ^ 3 - 4 * (t : ℚ) ^ 2 - 18 * t)

/-- **Third weight of the extended stack formula.** With $(x)_r$ the falling factorial,
`extendedP3 k t` is

$$P_3(k,t) = \frac{2(k-t+1)_2}{(k+1)_4\,(k+2t)_3}\bigl(k^4 + (7t-6)k^3 + (15t^2-32t+13)k^2 +
(7t^3-44t^2+45t-12)k \;-\; 4t^4 - 18t^3 + 48t^2 - 30t + 4\bigr),$$

where $(k-t+1)_2 = (k-t+1)(k-t)$ is computed in `ℚ` and the other two falling factorials are
`Nat.descFactorial`, with Lean's convention that division by $0$ gives $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1. -/
def extendedP3 (k t : ℕ) : ℚ :=
  2 * (((k : ℚ) - t + 1) * ((k : ℚ) - t)) /
      (((k + 1).descFactorial 4 : ℚ) * ((k + 2 * t).descFactorial 3 : ℚ)) *
    ((k : ℚ) ^ 4 + (7 * (t : ℚ) - 6) * k ^ 3 + (15 * (t : ℚ) ^ 2 - 32 * t + 13) * k ^ 2
      + (7 * (t : ℚ) ^ 3 - 44 * (t : ℚ) ^ 2 + 45 * t - 12) * k
      - 4 * (t : ℚ) ^ 4 - 18 * (t : ℚ) ^ 3 + 48 * (t : ℚ) ^ 2 - 30 * t + 4)

/-- **Fourth weight of the extended stack formula.** With $(x)_r$ the falling factorial
(`Nat.descFactorial`), `extendedP4 k t` is

$$P_4(k,t) = \frac{(t-1)(k+t+1)}{(k+1)_4\,(k+2t)_5}\,Q(k,t),$$

where

$$\begin{aligned} Q(k,t) = {} & 4k^6 + (16t-42)k^5 + (8t^2-106t+160)k^4 \;-\;
(24t^3-26t^2-204t+270)k^3 \\ & + (-10t^4+132t^3-244t^2-50t+196)k^2 \\ & +
(13t^5-8t^4-217t^3+468t^2-208t-48)k \;-\; 2t^6 - 20t^5 + 66t^4 + 68t^3 - 304t^2 + 192t,
\end{aligned}$$

with Lean's convention that division by $0$ gives $0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1. -/
def extendedP4 (k t : ℕ) : ℚ :=
  ((t : ℚ) - 1) * ((k : ℚ) + t + 1) /
      (((k + 1).descFactorial 4 : ℚ) * ((k + 2 * t).descFactorial 5 : ℚ)) *
    (4 * (k : ℚ) ^ 6 + (16 * (t : ℚ) - 42) * k ^ 5 + (8 * (t : ℚ) ^ 2 - 106 * t + 160) * k ^ 4
      - (24 * (t : ℚ) ^ 3 - 26 * (t : ℚ) ^ 2 - 204 * t + 270) * k ^ 3
      + (-10 * (t : ℚ) ^ 4 + 132 * (t : ℚ) ^ 3 - 244 * (t : ℚ) ^ 2 - 50 * t + 196) * k ^ 2
      + (13 * (t : ℚ) ^ 5 - 8 * (t : ℚ) ^ 4 - 217 * (t : ℚ) ^ 3 + 468 * (t : ℚ) ^ 2
        - 208 * t - 48) * k
      - 2 * (t : ℚ) ^ 6 - 20 * (t : ℚ) ^ 5 + 66 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3
      - 304 * (t : ℚ) ^ 2 + 192 * t)

/-- **Formula for saturated extended 2-regular simple stacks.** `extendedFormula n k` is

$$\sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}\binom{t}{n-2k-2-t+i}
P_i(k,t),$$

with $P_1, \dots, P_4$ the weights `extendedP1`, ..., `extendedP4` and $\binom{t}{n-2k-2-t+i}$
given by `intChoose`, so it is $0$ when $n - 2k - 2 - t + i < 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1, equation (1.3). -/
def extendedFormula (n k : ℕ) : ℚ :=
  ∑ t ∈ Finset.Icc 1 (k + 1), (((k + 1).choose t * (2 * t + k).choose (t - 1) : ℕ) : ℚ) *
    ((intChoose t ((n : ℤ) - 2 * k - 2 - t + 1) : ℚ) * extendedP1 k t +
      (intChoose t ((n : ℤ) - 2 * k - 2 - t + 2) : ℚ) * extendedP2 k t +
      (intChoose t ((n : ℤ) - 2 * k - 2 - t + 3) : ℚ) * extendedP3 k t +
      (intChoose t ((n : ℤ) - 2 * k - 2 - t + 4) : ℚ) * extendedP4 k t)

private theorem mem_arcs {n : ℕ} {a : ℕ × ℕ} :
    a ∈ arcs n ↔ 1 ≤ a.1 ∧ a.1 ≤ n ∧ 1 ≤ a.2 ∧ a.2 ≤ n ∧ a.1 < a.2 := by
  simp [arcs, Finset.mem_product, and_assoc]

private theorem eq_of_degree_le_one {D : Finset (ℕ × ℕ)} {v : ℕ} (h : degree D v ≤ 1)
    {a b : ℕ × ℕ} (ha : a ∈ D) (hb : b ∈ D) (hav : a.1 = v ∨ a.2 = v)
    (hbv : b.1 = v ∨ b.2 = v) : a = b :=
  Finset.card_le_one.mp h a (Finset.mem_filter.mpr ⟨ha, hav⟩) b (Finset.mem_filter.mpr ⟨hb, hbv⟩)

/-- **Regular simple stacks on short vertex sets are empty.** For natural numbers `m` and `n`
with $n \le m$, every $m$-regular simple stack on $[n]$ is the empty set of arcs.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (definitions of $m$-regular
simple stacks). -/
theorem eq_empty_of_le {m n : ℕ} (hnm : n ≤ m) {D : Finset (ℕ × ℕ)}
    (hD : IsRegularSimpleStack m n D) : D = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_arcs.mp (hD.1 ha)
  have h2 := hD.2.2.1 a ha
  omega

/-- **One saturated stack without arcs on short vertex sets.** For natural numbers `m` and `n`
with $n \le m$, the empty set of arcs is the only saturated $m$-regular simple stack on $[n]$:
$R_s(n, 0; m) = 1$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (definitions of $m$-regular
simple stacks and of saturation). -/
theorem saturatedCount_zero_of_le {m n : ℕ} (hnm : n ≤ m) : saturatedCount m n 0 = 1 := by
  rw [saturatedCount, Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · rintro rfl
    refine ⟨Finset.empty_subset _, ⟨⟨Finset.empty_subset _, ?_, ?_, ?_⟩, ?_⟩, rfl⟩
    · simp [IsNoncrossing]
    · simp
    · simp [degree]
    · intro a _ _ h
      exact Finset.insert_ne_empty a ∅ (eq_empty_of_le hnm h)

/-- **No saturated stack with arcs on short vertex sets.** For natural numbers `m` and `n` with
$n \le m$ and every `k : ℕ`, there is no saturated $m$-regular simple stack on $[n]$ with $k + 1$
arcs: $R_s(n, k + 1; m) = 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1 (definitions of $m$-regular
simple stacks and of saturation). -/
theorem saturatedCount_succ_of_le {m n : ℕ} (hnm : n ≤ m) (k : ℕ) :
    saturatedCount m n (k + 1) = 0 := by
  rw [saturatedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro D - ⟨⟨hD, -⟩, hk⟩
  rw [eq_empty_of_le hnm hD, Finset.card_empty] at hk
  omega

private theorem coeff_X_pow_mul_eq_zero {s : Fin 2} {p : ℕ} {e : Fin 2 →₀ ℕ} (he : e s < p)
    (φ : MvPowerSeries (Fin 2) ℚ) : coeff e (X s ^ p * φ) = 0 := by
  have h : ¬ Finsupp.single s p ≤ e := by
    rw [Finsupp.single_le_iff]
    omega
  rw [X_pow_eq, coeff_monomial_mul]
  simp [h]

/-- **The coefficient formula vanishes on short vertex sets.** For natural numbers `m` and `n`
with $n + 2 \le m$ and every `k : ℕ`, the coefficient $[x^{n-2k} y^k]$ of `stackSeries m k` is
$0$: `saturatedFormula m n k = 0`.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
theorem saturatedFormula_eq_zero {m n : ℕ} (hnm : n + 2 ≤ m) (k : ℕ) :
    saturatedFormula m n k = 0 := by
  unfold saturatedFormula
  split_ifs with hk
  swap
  · rfl
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  set U : MvPowerSeries (Fin 2) ℚ := 1 - X 1 + X 0 with hU
  set V : MvPowerSeries (Fin 2) ℚ := (1 - X 1) ^ 2 - X 0 ^ 2 with hV
  have hN : stackNumerator (p + 1) = X 1 * U + X 0 ^ p * V := by
    simp only [stackNumerator, hU, hV, Nat.add_sub_cancel]
    ring
  clear_value U V
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (X 1 * U + X 0 ^ p * V) (X 1 * U) (k + 1)
  rw [add_sub_cancel_left, mul_pow] at hc
  have hpow : stackNumerator (p + 1) ^ (k + 1) =
      X 1 ^ (k + 1) * U ^ (k + 1) + X 0 ^ p * (V * c) := by
    rw [hN]
    linear_combination hc
  rw [stackSeries, hpow, add_mul, map_add, mul_assoc (X 1 ^ (k + 1)), mul_assoc (X 0 ^ p),
    coeff_X_pow_mul_eq_zero, coeff_X_pow_mul_eq_zero, add_zero]
  · simp
    omega
  · simp

private theorem interior_free {m n : ℕ} {D : Finset (ℕ × ℕ)} (hD : IsRegularSimpleStack m n D)
    {a : ℕ × ℕ} (ha : a ∈ D) (hmin : ∀ b ∈ D, a.2 - a.1 ≤ b.2 - b.1)
    {b : ℕ × ℕ} (hb : b ∈ D) {v : ℕ} (hv1 : a.1 < v) (hv2 : v < a.2) : b.1 ≠ v ∧ b.2 ≠ v := by
  obtain ⟨hsub, hnc, -, hdeg⟩ := hD
  have hA := mem_arcs.mp (hsub ha)
  have hB := mem_arcs.mp (hsub hb)
  have hmb := hmin b hb
  constructor
  · rintro rfl
    rcases lt_trichotomy b.2 a.2 with h | h | h
    · omega
    · have := eq_of_degree_le_one (hdeg a.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha hb
        (Or.inr rfl) (Or.inr h)
      subst this
      omega
    · exact hnc a ha b hb ⟨hv1, hv2, h⟩
  · rintro rfl
    rcases lt_trichotomy b.1 a.1 with h | h | h
    · exact hnc b hb a ha ⟨h, hv1, hv2⟩
    · have := eq_of_degree_le_one (hdeg a.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha hb
        (Or.inl rfl) (Or.inl h)
      subst this
      omega
    · omega

/-- **Arc bound for regular simple stacks.** For natural numbers `m` and `n` and a nonempty
$m$-regular simple stack `D` on $[n]$, $2|D| + (m - 1) \le n$: the $2|D|$ endpoints of the arcs
and the at least $m - 1$ vertices strictly inside a shortest arc are distinct vertices of $[n]$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3 (remark after the proof of
Theorem 2). -/
theorem card_le_of_isRegularSimpleStack {m n : ℕ} {D : Finset (ℕ × ℕ)}
    (hD : IsRegularSimpleStack m n D) (hne : D.Nonempty) : 2 * D.card + (m - 1) ≤ n := by
  obtain ⟨a, ha, hmin⟩ := D.exists_min_image (fun b => b.2 - b.1) hne
  have hA := mem_arcs.mp (hD.1 ha)
  have hlen := hD.2.2.1 a ha
  set E : Finset ℕ := D.biUnion fun b => {b.1, b.2} with hEdef
  have hE : E.card = 2 * D.card := by
    rw [hEdef, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
      intro b hb
      have := mem_arcs.mp (hD.1 hb)
      exact Finset.card_pair_eq_two_iff.mpr (by omega)
    · intro b hb c hc hbc
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      apply hbc
      have hb' := mem_arcs.mp (hD.1 hb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      have hxn : x ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact eq_of_degree_le_one (hD.2.2.2 x hxn) hb hc (by tauto) (by tauto)
  have hdisj : Disjoint E (Finset.Ioo a.1 a.2) := by
    rw [Finset.disjoint_left]
    intro x hx hxI
    rw [hEdef, Finset.mem_biUnion] at hx
    obtain ⟨b, hb, hx⟩ := hx
    rw [Finset.mem_Ioo] at hxI
    have := interior_free hD ha hmin hb hxI.1 hxI.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  have hsub : E ∪ Finset.Ioo a.1 a.2 ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_Icc]
    rcases hx with hx | hx
    · rw [hEdef, Finset.mem_biUnion] at hx
      obtain ⟨b, hb, hx⟩ := hx
      have := mem_arcs.mp (hD.1 hb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · rw [Finset.mem_Ioo] at hx
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hE, Nat.card_Ioo, Nat.card_Icc] at hcard
  omega

/-- **Formula for the largest number of arcs of a regular simple stack.** For natural numbers
`m` and `n` with $m \ge 1$, the largest number of arcs of an $m$-regular simple stack on $[n]$ is
$\lfloor (n + 1 - m) / 2 \rfloor$ (with natural-number subtraction, so $0$ when $n + 1 < m$);
the nested arcs $(i + 1, n - i)$, $0 \le i < \lfloor (n + 1 - m) / 2 \rfloor$, attain it.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3 (remark after the proof of
Theorem 2: at most $\lfloor (n - m + 1)/2 \rfloor$ arcs). -/
theorem maxArcs_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : maxArcs m n = (n + 1 - m) / 2 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro D hD
    rw [Finset.mem_filter] at hD
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp
    · have := card_le_of_isRegularSimpleStack hD.2 hne
      omega
  · set c := (n + 1 - m) / 2 with hc
    set D₀ : Finset (ℕ × ℕ) := (Finset.range c).image fun i => (i + 1, n - i) with hD₀
    have hinj : Function.Injective fun i : ℕ => (i + 1, n - i) := by
      intro i j h
      have := congrArg Prod.fst h
      simpa using this
    have hcard : D₀.card = c := by
      rw [hD₀, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hmem : ∀ a ∈ D₀, ∃ i < c, a = (i + 1, n - i) := by
      intro a ha
      rw [hD₀, Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact ⟨i, Finset.mem_range.mp hi, rfl⟩
    have hstack : IsRegularSimpleStack m n D₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := hmem a ha
        rw [mem_arcs]
        dsimp only
        omega
      · intro a ha b hb
        obtain ⟨i, hi, rfl⟩ := hmem a ha
        obtain ⟨j, hj, rfl⟩ := hmem b hb
        dsimp only
        omega
      · intro a ha
        obtain ⟨i, hi, rfl⟩ := hmem a ha
        dsimp only
        omega
      · intro v _
        rw [degree, Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        obtain ⟨⟨i, hi, rfl⟩, hav⟩ := And.intro (hmem a ha.1) ha.2
        obtain ⟨⟨j, hj, rfl⟩, hbv⟩ := And.intro (hmem b hb.1) hb.2
        dsimp only at hav hbv
        have : i = j := by omega
        rw [this]
    calc c = D₀.card := hcard.symm
      _ ≤ maxArcs m n :=
        Finset.le_sup (f := Finset.card)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hstack.1, hstack⟩)

/-- **`k`-saturated stacks as saturated stacks with a given number of arcs.** For natural numbers
`k` and `n` with $k \le \lfloor (n - 1)/2 \rfloor$, where $\lfloor (n - 1)/2 \rfloor$ is computed
in `ℕ` (so it is $0$ at $n = 0$), $LO_k(n) = R_s(n, \lfloor (n - 1)/2 \rfloor - k; 2)$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3, equation (3.6). -/
theorem kSaturatedCount_eq (k n : ℕ) (hk : k ≤ (n - 1) / 2) :
    kSaturatedCount k n = saturatedCount 2 n ((n - 1) / 2 - k) := by
  have hmax : maxArcs 2 n = (n - 1) / 2 := by
    rw [maxArcs_eq (by norm_num)]
    congr 1
  rw [kSaturatedCount, saturatedCount, hmax]
  congr 1
  apply Finset.filter_congr
  intro D _
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, by omega⟩

/-- **No `k`-saturated stacks beyond the largest number of arcs.** For natural numbers `k` and
`n` with $\lfloor (n - 1)/2 \rfloor < k$, where $\lfloor (n - 1)/2 \rfloor$ is computed in `ℕ`,
there is no $k$-saturated 2-regular simple stack on $[n]$: $LO_k(n) = 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 3, equation (3.6). -/
theorem kSaturatedCount_eq_zero {k n : ℕ} (hk : (n - 1) / 2 < k) : kSaturatedCount k n = 0 := by
  have hmax : maxArcs 2 n = (n - 1) / 2 := by
    rw [maxArcs_eq (by norm_num)]
    congr 1
  rw [kSaturatedCount, hmax, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro D - ⟨-, h⟩
  omega

/-- **Small values of the counts of optimal and 1-saturated stacks.** The empty stack is the one
optimal 2-regular simple stack on $[0]$, $LO_0(0) = 1$, and there is no 1-saturated 2-regular
simple stack on $[n]$ for $n \le 4$: $LO_1(0) = LO_1(1) = LO_1(2) = LO_1(3) = LO_1(4) = 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Section 1, equation (1.1), and
Section 3 (after Corollary 2, quoting Clote 2006, Corollary 15). -/
theorem kSaturatedCount_small :
    kSaturatedCount 0 0 = 1 ∧ kSaturatedCount 1 0 = 0 ∧ kSaturatedCount 1 1 = 0 ∧
      kSaturatedCount 1 2 = 0 ∧ kSaturatedCount 1 3 = 0 ∧ kSaturatedCount 1 4 = 0 := by
  refine ⟨?_, kSaturatedCount_eq_zero (by norm_num), kSaturatedCount_eq_zero (by norm_num),
    kSaturatedCount_eq_zero (by norm_num), ?_, ?_⟩
  · rw [kSaturatedCount_eq 0 0 (by norm_num)]
    exact saturatedCount_zero_of_le (by norm_num)
  · rw [kSaturatedCount_eq 1 3 (by norm_num)]
    decide
  · rw [kSaturatedCount_eq 1 4 (by norm_num)]
    decide

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
