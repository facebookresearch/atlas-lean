# Count of roots of the half-power splitting polynomial in odd characteristic

Let $F$ be a finite [field](../../../Algebra/rings-and-fields/field.md) of odd order $q = p^w$ ($p > 2$ prime, $w \ge 1$), and define $M_1(T) = T^{(q - 1)/2} - 1 \in F[T]$. Then the zero set $\{a \in F : M_1(a) = 0\}$ is the set of nonzero squares in $F$ and has cardinality $(q - 1)/2$, while its complement $\{a \in F : M_1(a) \ne 0\}$ has cardinality $(q + 1)/2$ (consisting of $0$, where $M_1(0) = -1$, and the $(q - 1)/2$ nonsquares, where $M_1(a) = -2$). Consequently, for $a$ drawn uniformly from $F$,

$$
\mathbb{P}(M_1(a) = 0) = \frac{q - 1}{2q}, \qquad \mathbb{P}(M_1(a) \ne 0) = \frac{q + 1}{2q}.
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [The Galois field with pⁿ elements](../finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Euler's criterion for nonzero squares in a finite field of odd characteristic](finite-field-is-square-iff-pow.md)
- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.4.2, equation (20.5), pp. 535–536, and §20.5, Stage 2, pp. 540–541.
