# Strong atoms of integer-valued polynomials with square-free denominator

Consider the case $D=\mathbb Z$ of Frisch–Nakato's criterion. Write $\operatorname{Int}(\mathbb Z)=\{h\in\mathbb Q[x]:h(n)\in\mathbb Z\text{ for all }n\in\mathbb Z\}$. Let $f$ be a nonconstant element of this ring that is **image-primitive**: the gcd of its values on $\mathbb Z$ is $1$.

Choose its standard form, up to an overall sign,

$$
f=\frac{g}{b},\qquad g=\prod_{i\in I}g_i,
$$

where $b$ is a positive square-free integer, $I$ is a nonempty finite index set, and every $g_i\in\mathbb Z[x]$ is a nonconstant irreducible with coefficient gcd $1$. The positive fixed divisor of $g$, meaning the gcd of its integer values, is $b$. The factors are indexed; identical factors are not identified.

For a prime $p\mid b$, say that index $i$ is **quintessential for $p$** if some $w\in\mathbb Z$ satisfies

$$
p\mid g_i(w),\qquad p^2\nmid g_i(w),\qquad p\nmid g_j(w)\quad\text{for every } j\ne i.
$$

Form a simple undirected graph with vertex set $I$. Distinct $i,j$ are adjacent precisely when they are both quintessential for a common prime divisor of $b$; each index may use its own witness.

Then $f$ is a **strong atom** in $\operatorname{Int}(\mathbb Z)$ if and only if this graph is connected. Here a strong atom is an irreducible element $f$ such that, for every $n\ge1$, each factorization of $f^n$ into irreducibles has exactly $n$ factors, all associated to $f$ in $\operatorname{Int}(\mathbb Z)$.

## Depends on

- [Denominator of a rational polynomial](polynomial-denominator.md) gives the positive coefficient denominator $b$; Definitions 1.2–1.3 and Remark 1.5 (v3, p. 2) relate standard form, the fixed divisor and image-primitivity.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md) gives the irreducibility notion, and Definition 1.1 (v3, p. 2) compares factorizations up to permutation and unit multiples.
- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) is the graph convention in Definition 2.3(ii), with edges determined by the individual witnesses of Definition 2.1(ii) (v3, p. 3).
- [Integer-valued rational polynomials in a set of variables](../../../RingTheory/ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/integer-valued-polynomials-on-integer-tuples.md), in its one-variable case, gives the ring $\operatorname{Int}(\mathbb Z)$.
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units of $\operatorname{Int}(\mathbb Z)$ behind associated elements.
- [Primitive polynomial](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-polynomial.md) gives the coefficient-gcd condition on the factors $g_i$.
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md) gives $\mathbb Q[x]$ and $\mathbb Z[x]$.

## Proof depends on

- [A primitive polynomial that divides over the field of fractions divides over the ring](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-divisor-over-the-fraction-field.md)
- [Irreducible elements of the polynomial ring over a unique factorization domain](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/irreducible-elements-of-the-polynomial-ring.md)
- [The polynomial ring over a unique factorization domain is a unique factorization domain](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- Gauss's lemma carries the primitive irreducible factors to $\mathbb Q[x]$, where unique factorization is used to compare their exponents in divisors of powers of $f$ (Lemma 2.5, v3, pp. 4–5).
- Lemma 2.5(ii) and Theorem 2 (v3, pp. 4–6) give equal numerator exponents along every edge and propagate that equality along paths in the graph.
- Remark 3.1 and the proof of Theorem 3 (v3, pp. 6–7) use the square-free denominator, a partition with no crossing edge and atomicity of $\operatorname{Int}(\mathbb Z)$ to rule out a strong atom when the graph is disconnected.

## Expansion

Formalize the connectedness criterion in Theorem 3 for the ring of integer-valued polynomials on $\mathbb Z$.

## Sources

- Sophie Frisch and Sarah Nakato, [*Communications in Algebra* **48** (2020), no. 9](https://doi.org/10.1080/00927872.2020.1744618). Locators for [arXiv:1912.10535v3](https://arxiv.org/abs/1912.10535v3): Definitions 1.1–1.3 and Remark 1.5, p. 2; Definitions 2.1(ii) and 2.3(ii), p. 3; Lemma 2.5 and Theorem 2, pp. 4–6; Theorem 3 and proof, pp. 6–7.
- Mathlib, [`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L317-L319), for Gauss's lemma over the integers.
