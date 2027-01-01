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

- [Normalized complementary factors of a binomial polynomial power](normalized-factors.md), including integer-valuedness and the normalization at $n$.
- [Shifted valuation tests for factors](shifted-valuation-tests.md)
- [The shifted valuation equations force constant weights](constant-valuation-weights.md)

## Related results

- [Strong atoms of integer-valued polynomials with square-free denominator](https://github.com/facebookresearch/atlas-lean/blob/e5c549b1e4bde799f3d35c1590c5f65665917bb3/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/strong-atoms-with-square-free-denominator.md) uses a denominator restriction not imposed on $n!$ here (not read; unverified).
- [Unique factorization of powers of a normalized ordering product](https://github.com/facebookresearch/atlas-lean/blob/60cb0f0559cc6704e2ed8cedef5ba3bcf2fdc981/graph/roadmap/RingTheory/dedekind-domains/bhargava-p-orderings/absolute-irreducibility-of-ordering-products/powers-of-a-normalized-ordering-product.md) ([#48789](https://github.com/facebookresearch/atlas-lean/pull/48789)) is a local result for certain ordering products over a discrete valuation domain (not read; unverified).
- [A zero-kernel criterion for absolute irreducibility in an integer-valued polynomial ring](https://github.com/facebookresearch/atlas-lean/blob/e165c825eb5e33210e589a04adbe49e60bebb66e/graph/roadmap/Algebra/polynomials/denominators-of-rational-polynomials/fixed-divisor-kernels-over-valuation-domains/zero-kernel-criterion.md) also concerns a discrete valuation domain; its witness kernel is not the matrix kernel used here (not read; unverified).

## Sources

- [Rissner and Windisch](README.md#sources), Theorem 1, Definition 3.1 and Remark 3.3 (not read; unverified).
