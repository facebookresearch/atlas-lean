# Lower bound for small-section counts in the smooth case

**Lemma (Moriwaki, proof of Claim 6.2.1).** Let $X$ be a projective arithmetic variety of dimension $d$ whose generic fibre $X_{\mathbb Q}$ is smooth, and let $\bar L$ be a smooth hermitian line bundle on $X$ with underlying line bundle $L$. Assume that $L|_{X_{\mathbb Q}}$ is ample and that the first Chern form $c_1(\bar L)$ is positive on $X(\mathbb C)$. Suppose that for every integer $i>0$, the groups $H^{2i}(X,L^{\otimes m})$ are finite for all sufficiently large positive integers $m$, and their logarithmic cardinalities are $o(m^d)$ as $m\to\infty$. For each positive integer $m$ and each $s\in H^0(X,L^{\otimes m})$, write $\|s\|_{\sup}$ for the supremum on $X(\mathbb C)$ of the pointwise norm of $s$ for the induced metric on $L^{\otimes m}$. There exists a sequence of real numbers $(r_m)_{m\ge 1}$ with $r_m/m^d\to 0$ as $m\to\infty$ such that, for all sufficiently large $m$,

$$
\log\#\{s\in H^0(X,L^{\otimes m}):\|s\|_{\sup}\le 1\}
\ge \frac{m^d}{d!}\,\widehat{\deg}\bigl(\widehat{c}_1(\bar L)^d\bigr)+r_m,
$$

where $\widehat{\deg}(\widehat{c}_1(\bar L)^d)$ is the top arithmetic self-intersection of $\bar L$.

In Moriwaki's proof of Claim 6.2.1 (p. 41), arithmetic Riemann–Roch and the analytic torsion estimate give the displayed leading term, with an $o(m^d)$ error, for the arithmetic Euler characteristic $\widehat{\chi}(H^0(X,L^{\otimes m}),\|\cdot\|_{L^2})$ of the $L^2$-normed global sections lattice, plus the even cohomology log-cardinalities minus the odd ones. Solving for the arithmetic Euler characteristic gives a lower bound with the same leading term: the even terms are $o(m^d)$ by hypothesis, and the odd terms enter with a nonnegative sign.

The lattice estimate in Moriwaki's Proposition 2.1(1), as applied on p. 41, bounds the logarithmic count in the $L^2$ unit ball from below by that arithmetic Euler characteristic up to an $o(m^d)$ error. Gromov's inequality gives $\|s\|_{\sup}\le B_m\|s\|_{L^2}$ for a polynomially bounded factor $B_m\ge 1$, so the $L^2$ ball of radius $B_m^{-1}$ lies in the supremum-norm unit ball. The lattice norm-comparison estimate in Moriwaki's Proposition 2.1(3), as applied on p. 41, bounds the loss in the logarithmic count when the $L^2$ radius shrinks from $1$ to $B_m^{-1}$ by $o(m^d)$. This gives the stated supremum-norm bound.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../arithmetic-intersection-theory/arithmetic-variety.md)
- [Arithmetic degree and arithmetic intersection numbers](../../arithmetic-intersection-theory/arithmetic-intersection-numbers.md)

## Proof depends on

- [Small elements of normed lattices](../small-elements-of-normed-lattices.md)
- [Gromov's inequality](../gromov-inequality.md)

## Sources

- A. Moriwaki, "Continuity of volumes on arithmetic varieties", J. Algebraic Geom. 18 (2009), 407–457, <https://arxiv.org/abs/math/0612269v2>, §6, proof of Theorem 6.2, pp. 40–41: assumptions (a)–(c) and the displayed supremum-norm bound in the proof of Claim 6.2.1.
