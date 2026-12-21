# Polynomial approximation characterizes simply connected plane domains

Let $U\subseteq\mathbb C$ be a nonempty connected open set, possibly the whole plane. The following are equivalent:

1. $U$ is simply connected.
2. For each holomorphic $f:U\to\mathbb C$ there is a sequence of complex polynomials that converges to $f$ uniformly on every compact subset of $U$. The same sequence must work for all these compact sets.
3. For every nonempty compact $K\subset U$, its polynomial hull is contained in $U$, where

$$\widehat K=\{p\in\mathbb C: |P(p)|\le\sup_{z\in K}|P(z)|\ \text{for every complex polynomial }P\}.$$

The last condition concerns the hull in the whole plane. It does not require $\widehat K=K$.

## Depends on

- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): in the plane domain all continuous loops must be contractible in the domain.
- [Runge domains](../../several-complex-variables/long-and-fatou-bieberbach-domains/is-runge.md): in one complex variable the approximation property uses polynomials, not rational functions with finite poles outside the compact set.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the test polynomials and approximants are one-variable polynomials with complex coefficients.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact sets are taken inside the given open set; the empty compact set imposes no test.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): each polynomial is bounded on the compact set, and the hull tests its own supremum there.

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): for (2) to (3), suppose $p\in\widehat K\setminus U$. Approximate $1/(z-p)$ on $U$ by the sequence $P_j$ from (2). On $K$, the polynomials $R_j(z)=1-(z-p)P_j(z)$ tend uniformly to zero: the error is multiplied by at most $\max_{z\in K}|z-p|$. But $R_j(p)=1$ for all $j$, contradicting the defining inequality at $p$.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): for (3) to (1), suppose the complement of $U$ in the Riemann sphere separates as disjoint nonempty closed sets $E,S$, with $\infty\in S$. Then $E$ is a compact subset of the plane. Choose finitely many open discs covering $E$, each with its closed disc disjoint from $S$. Their union $O$ is bounded and $\partial O$ is a compact subset of $U$: it misses both $E$ and $S$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): for a polynomial $P$, the maximum of $|P|$ on $\overline O$ is attained on $\partial O$. Indeed, an interior maximum would make $P$ constant on a small disc by the maximum principle.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): a polynomial constant on a disc is constant everywhere, since after subtracting that constant it has infinitely many roots. Thus the maximum on $\overline O$ is attained on $\partial O$ even if an interior maximum occurs. It follows that $E\subseteq\widehat{\partial O}$, contradicting (3). This proves connectedness of the spherical complement; the planar criterion then gives (1).

## Expansion

Attach the equivalence of topological simple connectivity with connectedness of the spherical complement (Corollary 6.3.5 and Theorem 6.3.8), and Runge approximation on an open plane set with the only allowed pole at infinity when that complement is connected (Corollary 9.2.6), to complete the implications in Corollary 9.3.6.

## Related topics

- [Runge's theorem](../../../approximation-theory/runge.md): this compact-set theorem allows a denominator that is nonzero on the compact set. It does not by itself supply polynomial approximants on the domain.
- [Riemann mapping theorem](riemann-mapping-normalized.md): the normalized Riemann mapping theorem identifies a proper simply connected plane domain with the unit disc; here all three conditions also include the whole plane.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=215), v1.10 (November 5, 2026), §9.3, Definition 9.3.1, p. 214, and Corollary 9.3.6, statement p. 215 and proof p. 216. The proof uses the connected-complement criterion ([Theorem 6.3.8, p. 163](https://www.jirka.org/ca/ca.pdf#page=163); see also Corollary 6.3.5, pp. 159–160) and the polynomial case of [Corollary 9.2.6, p. 213](https://www.jirka.org/ca/ca.pdf#page=213). The polynomial test $R_j$ and the finite union of discs above are direct verifications of the last two implications, not the printed proof.
