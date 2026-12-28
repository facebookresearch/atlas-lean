# Successive quotients of prefix least common multiples

Let $a_1,a_2,\ldots$ be nonzero elements of a commutative gcd-domain $R$. Take $L_1=a_1$ and, for each $n\ge2$, choose a least common multiple $L_n$ of $a_1,\ldots,a_n$. Each $L_n$ is nonzero. Since $L_n$ is also a common multiple of the preceding terms, $L_{n-1}\mid L_n$.

The **lcm-sequence** has first term $c_1=a_1$. For $n\ge2$ its term $c_n$ is the quotient in $R$ determined by $L_{n-1}c_n=L_n$. For fixed representatives this equation specifies $c_n$ uniquely; varying the representatives changes it only by a unit. No strong divisibility assumption is made here.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- None beyond the statement prerequisites; the quotient uses divisibility and cancellation in the domain.

## Expansion

Define the successive lcm quotients using Nowicki, §1 (p. 3).

## Related results

- [Testing common multiples of a finite family](https://github.com/facebookresearch/atlas-lean/blob/1bba98a7ba73da6e8b99576cc09c9e87f14a0735/graph/roadmap/Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/common-multiples.md)

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](https://arxiv.org/pdf/1310.2416v1), arXiv:1310.2416v1 (9 October 2013), §1, p. 3, after Theorem 1.3. Published in *American Mathematical Monthly* 122 (2015), 958–966, [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958).
