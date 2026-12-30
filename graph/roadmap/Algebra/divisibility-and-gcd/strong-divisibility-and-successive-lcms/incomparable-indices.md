# Relative primality at incomparable divisor indices

Let $b_1,b_2,\ldots$ be nonzero elements of a commutative gcd-domain $R$ and set $a_n=\prod_{d\mid n}b_d$ for each positive integer $n$, using its positive divisors. Then $(a_n)$ has strong divisibility if and only if the following holds:

For every pair $m,n\ge1$ with **neither** $m\mid n$ **nor** $n\mid m$, every common divisor of $b_m$ and $b_n$ is a unit of $R$.

No coprimality condition is imposed on factors at comparable indices. Relative primality here means having a unit gcd; no Bézout identity is assumed.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)
- [Divisibility antichains](../../../NumberTheory/additive-number-theory/complete-sequences/complete-sequences-of-smooth-numbers/antichain.md)

## Proof depends on

- Nowicki, §1, Theorem 1.3 (p. 3), recalls the criterion without reproducing its proof; the missing input is the equivalence between the gcd condition on divisor products and relative primality for incomparable factor indices.

## Expansion

Formalize the incomparable-index criterion in Theorem 1.3 as recalled by Nowicki (p. 3).

## Related results

- [Common divisors of a finite family](https://github.com/facebookresearch/atlas-lean/blob/2a033dbc2f79f08689a2aa3aa3154b37f602fb21/graph/roadmap/Algebra/divisibility-and-gcd/extracting-the-gcd-of-a-finite-family/common-divisors.md)

## Sources

- Bliss–Fulan–Lovett–Sommars, as recalled in Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, Theorem 1.3, p. 3. Nowicki gives the gcd-domain statement. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
