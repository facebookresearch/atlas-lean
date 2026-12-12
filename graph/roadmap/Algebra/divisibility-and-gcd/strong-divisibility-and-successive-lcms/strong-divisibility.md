# Strong divisibility in a gcd-domain

Let $R$ be a commutative integral domain in which every pair of nonzero elements has a greatest common divisor. Consider a sequence $a_1,a_2,\ldots$ of nonzero elements of $R$.

The sequence has **strong divisibility** if, for every pair of positive integers $m,n$, the element $a_{\gcd(m,n)}$ is a greatest common divisor of $a_m$ and $a_n$. That is, it divides both terms and is divisible by each of their common divisors. A gcd in $R$ is determined only up to multiplication by a unit; the index $\gcd(m,n)$ is the usual positive integer.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- None beyond the statement prerequisites; this is a definition.

## Expansion

Define the gcd-domain sequence predicate of Nowicki, §1 (p. 3), with indices starting at one.

## Related results

- [Common divisors of a finite family](https://github.com/facebookresearch/atlas-lean/blob/2a033dbc2f79f08689a2aa3aa3154b37f602fb21/graph/roadmap/Algebra/divisibility-and-gcd/extracting-the-gcd-of-a-finite-family/common-divisors.md)
- [the natural-number predicate in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/DvdSequence.lean#L80-L82) (an analogous predicate with natural-number indices and values, allowing zero in both).

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, pp. 2–3. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
