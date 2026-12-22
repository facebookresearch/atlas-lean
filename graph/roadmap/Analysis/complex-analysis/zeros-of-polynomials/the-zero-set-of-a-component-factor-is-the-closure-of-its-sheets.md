# The zero set of a component factor is the closure of its sheets

Let $X$ be a pure codimension-one analytic subset of a polydisc $B\times D\subset\mathbb C^{n-1}\times\mathbb C$ centred at the origin (of dimension $n-1$ at each of its points). Let $P(b,w)$ be a Weierstrass polynomial in $w$ with coefficients holomorphic on $B$ that vanishes on $X$, such that for every $b\in B$ all zeros of $P(b,\cdot)$ lie in $D$. Assume the discriminant $\Delta$ of $P$ in $w$, a holomorphic function on $B$, is not identically zero, and let $E=\{b\in B:\Delta(b)=0\}$ be the discriminant set of $P$. Choose a connected component $C$ of $X\cap((B\setminus E)\times D)$. Over $B\setminus E$, form the monic polynomial in $w$ whose roots are the distinct values of $w$ on the sheets of $C$ over $b$, each taken once. Let $F(b,w)$ be this polynomial with its coefficients extended holomorphically to $B$.

Then

$$\{(b,w)\in B\times D:F(b,w)=0\}=\overline C^{\,B\times D}.$$

The closure is taken only inside $B\times D$. Roots may coincide in a fiber over $E$; the assertion does not give a labeling across $E$.

## Depends on

- [Is Weierstrass Polynomial](../several-complex-variables/weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the polynomial $P$ that fixes $E$ and $D$ is monic in $w$ with lower coefficients vanishing at the base origin.
- [Zero Set](../several-complex-variables/analytic-nullstellensatz/zero-set.md): the analytic set is locally the common zero set of holomorphic equations; here a representative in the product neighborhood is fixed.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): a component is a maximal connected subset in the subspace topology.
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the polynomial in the fiber variable is a product of linear factors; its coefficients, not a choice of ordering of the sheets, extend over the exceptional set.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): use the product polydisc as the ambient space.

## Proof depends on

- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): the holomorphic coefficients make $F$ continuous, so its zero set is relatively closed. It contains $C$, hence also its relative closure. Off $E$ the polynomial was constructed to have precisely the roots on $C$.
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): fix a root $(b_0,w_0)$ over $E$ and any product neighborhood of it. Take an arbitrarily small closed disc around $w_0$ inside its fiber neighborhood, with no zero of $F(b_0,\cdot)$ on its boundary. Such radii exist because the polynomial is monic. The modulus on that circle has a positive minimum (apply the maximum theorem to its negative).
- [Rouché's theorem on a disc](../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): continuity of the finitely many coefficients gives uniform convergence of $F(b,\cdot)$ to $F(b_0,\cdot)$ on the chosen circle as $b\to b_0$. Thus the difference has modulus below the minimum there for all $b$ sufficiently close. The number of roots in the small disc, counted with multiplicity, remains positive.
- [The complement of the zero set is dense](../several-complex-variables/zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): choose such a $b$ in the base neighborhood but outside $E$, using the density of $\{\Delta\ne0\}$. Any of the resulting roots gives a point of $C$ in the prescribed product neighborhood. This proves the reverse inclusion even at a multiple root.

## Related topics

- [Roots of a polynomial depend continuously on its coefficients](roots-of-a-polynomial-depend-continuously-on-its-coefficients.md): root stability controls the roots in a small disc counted with multiplicity; the closure statement identifies which analytic set they fill for a chosen component factor.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=188), v4.5 (December 9, 2026), §6.6, proof of Theorem 6.6.1, printed p. 188, from the construction of the monic polynomial for one component to the conclusion about its zero set; the proof of [Corollary 6.6.3, p. 189](https://www.jirka.org/scv/scv.pdf#page=189) uses this identification. The small-circle argument above spells out the persistence of roots invoked on p. 188.
