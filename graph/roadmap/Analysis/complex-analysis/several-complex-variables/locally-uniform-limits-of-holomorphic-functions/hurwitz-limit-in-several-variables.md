# Hurwitz's theorem for nowhere-zero holomorphic functions in several variables

Let $U\subseteq\mathbb C^n$ be a domain, and let $f_k:U\to\mathbb C$ be holomorphic with $f_k(z)\ne0$ for every $k$ and every $z\in U$. If $f_k$ converges uniformly on every compact subset of $U$ to $f$, then either $f$ vanishes on all of $U$ or $f$ has no zero in $U$.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a nonempty connected open set. The alternative concerns the whole domain.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the open set.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): uniform convergence on each compact set is required; no uniform estimate up to the boundary of $U$ is assumed.

## Proof depends on

- [Weierstrass convergence theorem in several variables](differentiable-on-of-tendsto-locally-uni.md): every point of $U$ has a compact neighborhood in $U$, so the convergence is locally uniform and $f$ is holomorphic.
- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): suppose $f$ is not identically zero but $f(p)=0$. Choose $r>0$ with $B(p,r)\subset U$ and then $q\in B(p,r/3)$ with $f(q)\ne0$. A line chosen arbitrarily through $p$ could lie in the zero set; the line through $p$ and this $q$ does not.
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): put $\gamma(t)=p+t(q-p)$ for $|t|<2$. Its image stays in $U$. The chain rule over $\mathbb C$, composing the complex-linear derivatives, shows that $h=f\circ\gamma$ and $h_k=f_k\circ\gamma$ are holomorphic in $t$. We have $h(0)=0$ and $h(1)\ne0$, whereas every $h_k$ is nowhere zero.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): apply this to $h$ on $|t|<3/2$. Choose $0<\rho<1$ so that zero is its only zero in $|t|\le\rho$.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): $|h|$ has a positive minimum on $|t|=\rho$. The image of that circle under $\gamma$ is compact in $U$, so eventually $|h_k-h|$ is smaller than this minimum on the entire circle.
- [Rouché's theorem on a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): $h$ and $h_k$ then have the same number of zeros in $|t|<\rho$, counted with multiplicity. This number is positive for $h$ but zero for $h_k$, a contradiction. The isolated zero used here is a zero of the one-variable restriction, not necessarily an isolated zero of $f$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=26), v4.5 (December 9, 2026), §1.2. The dichotomy is posed as an exercise in Exercise 1.2.16, printed p. 26, with a hint to use the one-variable result. For the one-variable zero count see Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=142), v1.10 (November 5, 2026), Theorem 5.4.6, p. 142; the one-variable dichotomy is posed as an exercise in Exercise 5.4.14, p. 143.
- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/pdf/0707.2340v2), arXiv:0707.2340v2 (2008), §4.4, proof of Theorem 4.20, p. 30, for the application to polynomial limits. The [version record](https://arxiv.org/abs/0707.2340v2) identifies this as the final version for *J. Amer. Math. Soc.*
- Julius Borcea and Petter Brändén, [*Applications of stable polynomials to mixed determinants: Johnson’s conjectures, unimodality, and symmetrized Fischer products*](https://arxiv.org/pdf/math/0607755v5), arXiv:math/0607755v5 (2008), Theorem 2.3, p. 4. The [record](https://arxiv.org/abs/math/0607755) calls this the final version and lists *Duke Math. J.*
