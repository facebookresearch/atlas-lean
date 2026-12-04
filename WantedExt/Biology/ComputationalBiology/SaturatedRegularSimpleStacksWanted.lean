/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-!
# Enumeration of saturated regular simple stacks

Guo, Jin, Sun and Weng (2021) count saturated noncrossing arc diagrams with a minimum arc length
through a semi-bijective algorithm: the Schmitt–Waterman bijection to linear trees, followed by
a bijection to forests of small trees. The diagrams, the classes of stacks and the counts are the
ones of `Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks`, which also proves
the cases that need no enumeration: $n \le m$, the vanishing of the coefficient formula for
$n + 2 \le m$, the largest number of arcs, the relation between $LO_k$ and $R_s$, and
$LO_0(0) = 1$ and $LO_1(n) = 0$ for $n \le 4$.

The statements recorded here:

* `saturatedCount_eq_saturatedFormula`: for natural numbers `m`, `n` and `k` with $m \ge 1$ and
  $n \ge m - 1$, $R_s(n, k; m)$ is the coefficient of $x^{n-2k} y^k$ in `stackSeries m k`
  (Theorem 2).
* `saturatedCount_two_eq_saturatedFormulaTwo`: for natural numbers `n` and `k` with $n \ge 1$,
  $R_s(n, k; 2)$ is the binomial sum `saturatedFormulaTwo n k` (Corollary 1).
* `kSaturatedCount_zero_of_odd`, `kSaturatedCount_zero_of_even`: for every odd `n`,
  $LO_0(n) = 1$, and for every even `n` with $n \ge 2$, $LO_0(n) = n(n+2)/8$ (Clote 2006).
* `kSaturatedCount_one_of_odd`, `kSaturatedCount_one_of_even`: for every odd `n` with $n \ge 3$,
  $LO_1(n) = \frac{(n-1)(n-3)}{192}(n^2 + 8n + 31)$, and for every even `n` with $n \ge 2$,
  $LO_1(n) = \frac{(n-2)(n-4)}{9216}(n^4 + 12n^3 + 68n^2 - 288n - 2304)$ (Corollary 2).
* `extendedSaturatedCount_eq_extendedFormula`: for natural numbers `n` and `k` with $n \ge 6$
  and $k \ge 3$, $ELO(n, k)$ is the double sum of Theorem 1.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), Theorem 1 and equation (1.3), Theorem 2 and
equation (3.2), Corollary 1 and equation (3.4), Corollary 2 and equation (3.7), equation (1.1);
P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol. 13(9)
(2006), 1640–1657, Corollary 13.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **Enumeration of saturated regular simple stacks by a coefficient formula.** For natural numbers
`m`, `n` and `k` with $m \ge 1$ and $n \ge m - 1$, the number $R_s(n, k; m)$ of saturated
$m$-regular simple stacks on $[n]$ with $k$ arcs is the coefficient of $x^{n-2k} y^k$ in

$$\frac{\bigl(y - y^2 + xy + x^{m-1}(1-y)^2 - x^{m+1}\bigr)^{k+1}}
{(k+1)(1-x)^{k+1}(1-y)^{2(k+1)}},$$

which is $0$ when $2k > n$.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
public theorem_wanted saturatedCount_eq_saturatedFormula (m n k : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n + 1) :
    (saturatedCount m n k : ℚ) = saturatedFormula m n k

/-- **Enumeration of saturated 2-regular simple stacks by binomial sums.** For natural numbers
`n` and `k` with $n \ge 1$, the number of saturated 2-regular simple stacks on $[n]$ with $k$ arcs
is

$$R_s(n, k; 2) = \frac{1}{k+1}\sum_{t=1}^{k+1}\binom{k+1}{t}\binom{2t+k-1}{t-1}
\binom{t}{n-2k-t},$$

with $\binom{t}{n-2k-t} = 0$ when $n - 2k - t < 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 1, equation (3.4). -/
public theorem_wanted saturatedCount_two_eq_saturatedFormulaTwo (n k : ℕ) (hn : 1 ≤ n) :
    (saturatedCount 2 n k : ℚ) = saturatedFormulaTwo n k

/-- **One optimal 2-regular simple stack on an odd number of vertices.** For every odd natural
number `n`, there is exactly one 2-regular simple stack on $[n]$ with the largest number of arcs:
$LO_0(n) = 1$.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1). -/
public theorem_wanted kSaturatedCount_zero_of_odd (n : ℕ) (hn : Odd n) :
    kSaturatedCount 0 n = 1

/-- **Number of optimal 2-regular simple stacks on an even number of vertices.** For every even
natural number `n` with $n \ge 2$, the number of 2-regular simple stacks on $[n]$ with the largest
number of arcs is $LO_0(n) = n(n+2)/8$.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1). -/
public theorem_wanted kSaturatedCount_zero_of_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    (kSaturatedCount 0 n : ℚ) = n * (n + 2) / 8

/-- **Number of 1-saturated 2-regular simple stacks on an odd number of vertices.** For every odd
natural number `n` with $n \ge 3$, the number of 1-saturated 2-regular simple stacks on $[n]$ is

$$LO_1(n) = \frac{(n-1)(n-3)}{192}\,(n^2 + 8n + 31).$$

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 2, equation (3.7). -/
public theorem_wanted kSaturatedCount_one_of_odd (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) :
    (kSaturatedCount 1 n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 3) / 192 * ((n : ℚ) ^ 2 + 8 * n + 31)

/-- **Number of 1-saturated 2-regular simple stacks on an even number of vertices.** For every
even natural number `n` with $n \ge 2$, the number of 1-saturated 2-regular simple stacks on $[n]$
is

$$LO_1(n) = \frac{(n-2)(n-4)}{9216}\,(n^4 + 12n^3 + 68n^2 - 288n - 2304).$$

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Corollary 2, equation (3.7). -/
public theorem_wanted kSaturatedCount_one_of_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    (kSaturatedCount 1 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 9216 *
      ((n : ℚ) ^ 4 + 12 * (n : ℚ) ^ 3 + 68 * (n : ℚ) ^ 2 - 288 * n - 2304)

/-- **Enumeration of saturated extended 2-regular simple stacks.** For natural numbers
`n` and `k` with $n \ge 6$ and $k \ge 3$, the number of saturated extended 2-regular simple stacks
on $[n]$ with $k$ arcs is

$$ELO(n, k) = \sum_{t=1}^{k+1}\sum_{i=1}^{4}\binom{k+1}{t}\binom{2t+k}{t-1}
\binom{t}{n-2k-2-t+i}P_i(k,t),$$

with the rational functions $P_1, \dots, P_4$ of `extendedP1`, ..., `extendedP4` and
$\binom{t}{n-2k-2-t+i} = 0$ when $n - 2k - 2 - t + i < 0$.

Source: Guo, Jin, Sun and Weng, arXiv:2112.13087 (2021), Theorem 1, equation (1.3). -/
public theorem_wanted extendedSaturatedCount_eq_extendedFormula (n k : ℕ) (hn : 6 ≤ n)
    (hk : 3 ≤ k) :
    (extendedSaturatedCount n k : ℚ) = extendedFormula n k

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
