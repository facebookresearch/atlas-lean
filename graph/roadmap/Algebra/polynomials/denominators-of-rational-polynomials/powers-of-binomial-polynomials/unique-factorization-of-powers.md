# Powers of binomial polynomials factor uniquely in the integer-valued polynomial ring

Work in the ring

$$
\operatorname{Int}(\mathbb Z)=\{f\in\mathbb Q[x]:f(a)\in\mathbb Z\text{ for every }a\in\mathbb Z\}.
$$

For an integer $n\ge1$ define

$$
B_n(x)=\binom{x}{n}=\frac{1}{n!}\prod_{i=0}^{n-1}(x-i).
$$

This polynomial takes integer values because the product of $n$ consecutive integers is divisible by $n!$.

**Every $B_n$ is absolutely irreducible in $\operatorname{Int}(\mathbb Z)$.** Here this means that $B_n$ is irreducible in that ring and that, for every integer $m\ge1$, the only factorization of $B_n^m$ into irreducibles is the product of $m$ copies of $B_n$, up to order and units. Explicitly, if $B_n^m=F_1\cdots F_r$ with each $F_j$ irreducible in $\operatorname{Int}(\mathbb Z)$, then $r=m$ and each $F_j$ is $B_n$ times a unit of $\operatorname{Int}(\mathbb Z)$. This includes $B_1=x$ (Remark 3.3). It concerns powers in the same ring, not factorization after extending the coefficient field.

## Depends on

- [Integer-valued rational polynomials in a set of variables](../../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/integer-valued-polynomials-on-integer-tuples.md), with one variable, for $\operatorname{Int}(\mathbb Z)$.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the ambient polynomial ring with coefficient field $\mathbb Q$; it is the values at integers, not the coefficients, that must be integral.
- The [Binomial polynomial](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/binomial-polynomial.md) with shift zero and degree $n$ is the image of the displayed polynomial under $\mathbb Q[x]\hookrightarrow\mathbb R[x]$.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md) gives the factorization condition in the multiplicative monoid of $\operatorname{Int}(\mathbb Z)$.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) defines the units of a ring, here of $\operatorname{Int}(\mathbb Z)$; the irreducible factors are compared up to them.

## Proof depends on

- For $n,m\ge2$, Proposition 3.5 (v4, p. 5) uses [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md) for $\mathbb Q[x]$, and evaluation at $x=n$, to express two complementary factors of $B_n^m$ up to signs as products of $(x-i)/(n-i)$ with complementary nonnegative exponents.
- Proposition 3.13 (v4, pp. 7–8) puts both exponent vectors in the rational kernel of the valuation matrix $A_n$ of Definition 3.10: its rows compare the prime valuations of the linear factors at selected integers with their valuations at $n$.
- Proposition 3.15 (v4, p. 8) reduces absolute irreducibility to showing that $A_n$ has rank $n-1$, since then the kernel consists just of constant vectors and the normalized factors are powers of $B_n$ up to signs.
- Corollary 5.12 (v4, p. 16) establishes the prime-index case by obtaining this rank when $n$ is prime.
- Corollary 5.15 (v4, p. 20) completes the composite-index case using the rank calculation for composite $n$.

## Expansion

Formalize the binomial polynomials as elements of the integer-valued polynomial ring and prove the uniqueness assertion for irreducible factorizations of their positive powers.

## Related results

- [Strong atoms of integer-valued polynomials with square-free denominator](https://github.com/facebookresearch/atlas-lean/blob/e5c549b1e4bde799f3d35c1590c5f65665917bb3/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/strong-atoms-with-square-free-denominator.md) uses a denominator restriction not imposed on $n!$ here.
- [Unique factorization of powers of a normalized ordering product](https://github.com/facebookresearch/atlas-lean/blob/60cb0f0559cc6704e2ed8cedef5ba3bcf2fdc981/graph/roadmap/RingTheory/dedekind-domains/bhargava-p-orderings/absolute-irreducibility-of-ordering-products/powers-of-a-normalized-ordering-product.md) ([#48789](https://github.com/facebookresearch/atlas-lean/pull/48789)) is a local result for certain ordering products over a discrete valuation domain.
- [A zero-kernel criterion for absolute irreducibility in an integer-valued polynomial ring](https://github.com/facebookresearch/atlas-lean/blob/e165c825eb5e33210e589a04adbe49e60bebb66e/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/fixed-divisor-kernels-over-valuation-domains/zero-kernel-criterion.md) also concerns a discrete valuation domain; its witness kernel is not the matrix kernel used here.

## Sources

- Roswitha Rissner and Daniel Windisch, [*Absolute irreducibility of the binomial polynomials*](https://doi.org/10.1016/j.jalgebra.2021.03.007), *Journal of Algebra* **578** (2021), 92–114. Locators for [arXiv:2009.02322v4](https://arxiv.org/abs/2009.02322v4): setup, p. 1; Theorem 1, Definition 3.1 and Remark 3.3, p. 4; the factor and rank arguments, pp. 5–8, 16 and 20. The introduction (pp. 1–2) recalls ordinary irreducibility from earlier work and credits McClain with the earlier absolute irreducibility result for prime indices.
