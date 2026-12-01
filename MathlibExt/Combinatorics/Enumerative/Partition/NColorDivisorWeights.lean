/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts

/-!
# Divisor weights for n-color partitions

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*, INTEGERS 25
  (2025), A94, pp. 1–11, Corollary 3 (p. 6), for the use of the sum of the even divisors.
  https://math.colgate.edu/~integers/z94/z94.pdf
-/

namespace MetaMathlibExt.NColorParts

/-- **Weighted sum of even divisors.** For every natural number $j$ and weight $c$, the sum of
$d c$ over the even positive divisors $d$ of $j$ is $\sigma_{\mathrm{even}}(j)\,c$. The sum is
empty for $j=0$. -/
public theorem sum_evenDivisors_mul (j c : ℕ) :
    ∑ d ∈ j.divisors.filter Even, d * c = sigmaEven j * c := by
  rw [sigmaEven, Finset.sum_mul]

end MetaMathlibExt.NColorParts
