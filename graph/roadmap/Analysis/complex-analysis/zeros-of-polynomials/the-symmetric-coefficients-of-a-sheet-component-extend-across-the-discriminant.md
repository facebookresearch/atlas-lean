# The symmetric coefficients of a sheet component extend across the discriminant

Let $B\times D\subset\mathbb C^{n-1}\times\mathbb C$ be a product polydisc centred at the origin, with $B$ a polydisc and $D$ a disc, and let $X\subset B\times D$ be an analytic subvariety of pure codimension one. Let $P\in\mathcal O(B)[w]$ be a Weierstrass polynomial (monic in $w$, its other coefficients holomorphic on $B$ and vanishing at the origin) that vanishes on $X$, such that for every $b\in B$ all zeros of $P(b,\cdot)$ lie in $D$. Let $\Delta$ be the discriminant function of $P$ counting geometrically distinct zeros: a holomorphic function on $B$, not identically zero, for which there is an integer $m$ such that $P(b,\cdot)$ has exactly $m$ distinct zeros when $\Delta(b)\ne0$ and fewer than $m$ when $\Delta(b)=0$. (This is not the discriminant of $P$ counted with multiplicity, which can vanish identically.) Let $E=\{b\in B:\Delta(b)=0\}$. Over $B\setminus E$, choose one connected component $C$ of the sheeted set $X\cap((B\setminus E)\times D)$. Suppose that above each $b\in B\setminus E$ this component has $k\ge1$ distinct values in $D$, given locally by holomorphic labels $\alpha_1,\ldots,\alpha_k$.

The coefficients of the monic polynomial

$$F(b,w)=\prod_{j=1}^k(w-\alpha_j(b))$$

are single-valued holomorphic functions on $B\setminus E$ and extend uniquely to holomorphic functions on $B$. Thus $F$ extends as a monic polynomial in $w$ with holomorphic coefficients on the base. This makes no choice of a global ordering of the roots and does not extend any individual label across $E$.

## Depends on

- [Is Weierstrass Polynomial](../several-complex-variables/weierstrass-preparation-theorem/is-weierstrass-polynomial.md): the polynomial $P$ vanishing on $X$ is a Weierstrass polynomial in the fiber variable; the linked page states the notion for germs at the origin.
- [Zero Set](../several-complex-variables/analytic-nullstellensatz/zero-set.md): locally an analytic set is given by common zeros of holomorphic equations; the component is taken in the fixed product representative.
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the polynomial variable is the fiber coordinate; the coefficients are functions of the base point.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphicity of the labels and coefficients is complex differentiability on their open domains.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): the selected component consists of the sheets in one maximal connected subset, not necessarily all sheets.

## Proof depends on

- [Symmetric polynomials in the roots are polynomials in the coefficients](../../../Algebra/polynomials/symmetric-polynomial-in-esymm.md): by the coefficient formula for a monic split polynomial, the coefficient of $w^{k-j}$ is $(-1)^j$ times the sum of all products of $j$ distinct labels. Each such sum is locally holomorphic, and relabeling the same $k$ values permutes its summands.
- [Holomorphic coefficient sheaf condition](../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): the coefficient functions computed with two local orderings agree on their overlap, so they glue over $B\setminus E$. Choose $R$ with $|w|\le R$ for every $w$ in the bounded fiber disc $D$. The coefficient of $w^{k-j}$ has modulus at most $\binom{k}{j}R^j$. Thus each coefficient is bounded even when the parameter approaches $E$, as required for Riemann extension across a holomorphic zero set.
- [The complement of the zero set is dense](../several-complex-variables/zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): $B\setminus E$ is dense in $B$, since $\Delta$ is not identically zero. Two holomorphic extensions of any coefficient must therefore coincide by continuity. The leading coefficient remains the constant one.

## Expansion

Attach bounded holomorphic extension across the zero set of a non-identically-zero holomorphic function of several variables (Theorem 1.6.1, pp. 40–41), applied to each coefficient in the proof on p. 188.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=188), v4.5 (December 9, 2026), §6.6, proof of Theorem 6.6.1, printed p. 188, from the selection of one component through extension of its polynomial coefficients. The bounded extension invoked there is [Theorem 1.6.1, pp. 40–41](https://www.jirka.org/scv/scv.pdf#page=40).
