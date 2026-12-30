# The prefix lcm criterion for strong divisibility

Let $R$ be a commutative gcd-domain and $(a_n)_{n\ge1}$ any sequence of nonzero elements. Use its lcm-sequence: $c_1=a_1$ and $c_n=L_n/L_{n-1}$ for $n\ge2$, where $L_1=a_1$ and $L_n$ is a least common multiple of the first $n$ terms.

Then $(a_n)$ has strong divisibility **if and only if**, for every $n\ge1$,

$$a_n\ \text{is associated to}\ \prod_{d\mid n}c_d.$$

The factors are indexed by the positive divisors of $n$, not by all indices from $1$ through $n$. Association means equality after multiplication by a unit of $R$; it makes the test independent of the choices of prefix lcms. The criterion uses these particular quotients, not an arbitrary divisor-product representation.

## Depends on

- [Strong divisibility in a gcd-domain](gcd-of-sequence-terms.md)
- [Successive quotients of prefix least common multiples](prefix-lcm-quotients.md)

## Proof depends on

- [The unique divisor factors of a strong divisibility sequence](unique-divisor-factors.md)
- [Relative primality at incomparable divisor indices](incomparable-indices.md)
- Nowicki, §2 (pp. 4–5), uses the common-factor rule for lcms and the relatively-prime product rules of Proposition 1.1 (p. 3) to compare successive prefixes with divisor products.

## Expansion

Formalize both implications of the prefix-lcm test in Nowicki, Theorem 2.1 (pp. 4–5).

## Related results

- [Testing common multiples of a finite family](https://github.com/facebookresearch/atlas-lean/blob/1bba98a7ba73da6e8b99576cc09c9e87f14a0735/graph/roadmap/Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/common-multiples.md)
- [Common divisors of a finite family](https://github.com/facebookresearch/atlas-lean/blob/2a033dbc2f79f08689a2aa3aa3154b37f602fb21/graph/roadmap/Algebra/divisibility-and-gcd/extracting-the-gcd-of-a-finite-family/common-divisors.md)

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §2, Theorem 2.1, pp. 4–5; the convention concerning units is in §1, p. 3. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
