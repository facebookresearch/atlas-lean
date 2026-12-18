# Root sign counts under Schur–Szegő composition

Let $P,Q\in\mathbb R[x]$ both have degree $n\ge1$. Write their coefficients with the binomial weights separated:

$$
P(x)=\sum_{j=0}^{n}\binom{n}{j}a_jx^j,
\qquad Q(x)=\sum_{j=0}^{n}\binom{n}{j}b_jx^j.
$$

Suppose that the roots of $P$, counted with multiplicity, consist of $u$ negative roots, $v$ roots at zero and $w$ positive roots, where $u+v+w=n$. Suppose also that every complex root of $Q$ is real and strictly negative. Then the Schur–Szegő composition

$$
(P*Q)(x)=\sum_{j=0}^{n}\binom{n}{j}a_jb_jx^j
$$

has $u$ negative roots, $v$ roots at zero and $w$ positive roots, again counted with multiplicity. In particular, degree-$n$ polynomials whose roots are all strictly negative are closed under this composition.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here with real coefficients, for the two degree-$n$ inputs and the output.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), for the ordinary binomial weights in the three coefficient expansions.
- [Real-rooted polynomials](../is-real-rooted.md), with the root multiset split according to whether a root is below, equal to or above zero.
- [Schur–Szegő composition](composition.md)

## Proof depends on

- Kostov–Shapiro, Proposition 2 (p. 1), supplies real-rootedness of the composition along the deformation of the negative roots of the second factor.
- In the proof of Proposition 5 (p. 3), $(1+x)^n$ is the identity for composition and the constant term of a composition is the product of the constant terms.
- [Roots of a polynomial depend continuously on its coefficients](../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md) is used after factoring out $x^v$ along the deformation to $c(1+x)^n$, where $c$ is the leading coefficient of $Q$.
- [Coefficients of a product of affine linear polynomials](../../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md), for the zero-root case: all coefficients of the strictly negative-rooted factor are nonzero, so the zero multiplicity stays exactly $v$ along the deformation.
- [Identity for Schur–Szegő composition](identity.md)
- [Constant term of a Schur–Szegő composition](constant-term.md)
- [Schur–Szegő composition preserves real-rootedness with a same-sign factor](real-rootedness.md)

## Expansion


Move each root of $Q$ linearly to $-1$, keeping the nonzero leading coefficient $c$ fixed. Each intermediate factor has strictly negative roots, hence all its coefficients are nonzero. Its composition with $P$ therefore has degree $n$ and zero multiplicity exactly $v$. Factor out $x^v$: the remaining polynomial has fixed degree and nonzero constant term, and all its roots stay real. Continuity prevents any of them from crossing zero. At the endpoint the second factor is $c(1+x)^n$, so the composition is $cP$ and has the same root counts as $P$.

## Sources

- Vladimir Kostov and Boris Shapiro, [*On the Schur–Szegő composition of polynomials*](https://doi.org/10.1016/j.crma.2006.06.007), *Comptes Rendus Mathématique. Académie des Sciences, Paris* **343** (2006), no. 2, 81–86. Locators refer to [arXiv:math/0605377v1](https://arxiv.org/abs/math/0605377v1): coefficient convention and the classes indexed by root signs, p. 1; Proposition 5, p. 2; proof in §1, p. 3.
