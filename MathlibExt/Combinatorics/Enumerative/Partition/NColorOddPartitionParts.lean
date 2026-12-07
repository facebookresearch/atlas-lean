/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The total number of parts of n-color partitions into odd parts

For $m \ge 1$, counting the parts over all $n$-color partitions of $m$ whose parts have odd size
agrees with the convolution of the odd-divisor sum and the number of all-odd $n$-color partitions.
We split the total by the parity of the number of parts and use the parity-summed formula.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  [INTEGERS 25 (2025), Article A94](https://math.colgate.edu/~integers/z94/z94.pdf),
  pp. 1–11, Corollary 10 (p. 8) and Corollary 12 (p. 10).
* `MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum`,
  `MetaMathlibExt.nColor_oddPartitionParts_byParity_eq_sum_sigmaOdd` formalizes Corollary 12.
-/

namespace MetaMathlibExt

/-- **Number of parts in n-color partitions into odd parts as a divisor sum.** For $i \ge 0$ let
$Q(O, i)$ be the total number of parts, counted with multiplicity, over the $n$-color partitions
of $i$ into odd parts (every part has odd size), and let $C(O, i)$ be the number of such
partitions. Then for every $m \ge 1$,
$$
Q(O, m) = \sum_{k=1}^{m} \sigma_{\mathrm{odd}}(k)\, C(O, m-k),
$$
where $\sigma_{\mathrm{odd}}(k)$ is the sum of the odd divisors of $k$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 10 (`integers-2025-A94-cor-10`). -/
public theorem nColor_oddPartitionParts_eq_sum_sigmaOdd (m : ℕ) (hm : 1 ≤ m) :
    ∑ s ∈ (nColorPartitions m).filter (fun s => ∀ p ∈ s, Odd p.1), s.card =
      ∑ k ∈ Finset.Icc 1 m,
        sigmaOdd k * ((nColorPartitions (m - k)).filter fun s => ∀ p ∈ s, Odd p.1).card := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((nColorPartitions m).filter fun s => ∀ p ∈ s, Odd p.1)
    (fun s => Even s.card) Multiset.card
  simp only [Finset.filter_filter, Nat.not_even_iff_odd] at hsplit
  exact hsplit.symm.trans (nColor_oddPartitionParts_byParity_eq_sum_sigmaOdd m hm)

end MetaMathlibExt
