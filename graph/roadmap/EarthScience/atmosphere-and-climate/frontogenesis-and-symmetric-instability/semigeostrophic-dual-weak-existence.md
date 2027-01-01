# Weak existence for the dual semigeostrophic equations, as a statement

Let $\Omega\subset\mathbb R^3$ be bounded and open with Lebesgue volume one. Let $1<p<\infty$ and let $\nu_0:\mathbb R^3\to[0,\infty)$ be Borel measurable, compactly supported, of integral one and in $L^p(\mathbb R^3)$. For every $T>0$ there exist a jointly Borel measurable function $\nu:\mathbb R\times\mathbb R^3\to\mathbb R$, a family of real functions $P_t^*$ on $\mathbb R^3$ indexed by real $t$, and real constants $R,C$ with the following properties.

Write $\nu_t(X)=\nu(t,X)$. In the [dual velocity](semigeostrophic-dual-system.md)

$$
w_t(X)=J(X-\nabla P_t^*(X)),\qquad J(a_1,a_2,a_3)=(-a_2,a_1,0),
$$

the components of a gradient are the Fréchet derivative applied to the coordinate vectors. Take the derivative to be zero where it does not exist. The star labels an unknown convex potential; no separate primal pressure or time regularity of the potential is required. Integrals use the [Bochner convention](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md), with value zero for a nonintegrable integrand.

At time zero $\nu(0,X)=\nu_0(X)$ for every $X$. For every $t\in[0,T]$:

- $\nu_t$ is everywhere nonnegative and vanishes wherever $\max_i |X_i|>R$. It belongs to $L^p(\mathbb R^3)$ with norm at most $C$.
- $P_t^*$ is convex on $\mathbb R^3$. For every bounded continuous $g:\mathbb R^3\to\mathbb R$,

    $$
    \int_{\mathbb R^3}g(\nabla P_t^*(X))\nu_t(X)\,dX=\int_\Omega g(x)\,dx.
    $$

    For Lebesgue-almost every $X$ with $\nu_t(X)>0$, $\nabla P_t^*(X)\in\overline\Omega$.
- For every $\psi\in C_c^1(\mathbb R^3)$, $\int_{\mathbb R^3}w_t\cdot\nabla\psi\,dX=0$.

For every $\varphi\in C_c^1(\mathbb R\times\mathbb R^3)$ vanishing for $t\ge T$,

$$
\int_0^T\!\int_{\mathbb R^3}\nu_t(X)
  (\partial_t\varphi(t,X)+w_t(X)\cdot\nabla_X\varphi(t,X))\,dX\,dt
 +\int_{\mathbb R^3}\nu_0(X)\varphi(0,X)\,dX=0.
$$

## Sources

- J.-D. Benamou and Y. Brenier, *Weak existence for the semigeostrophic equations formulated as a coupled Monge–Ampère/transport problem*, SIAM J. Appl. Math. 58 (1998), no. 5, 1450–1461, [doi:10.1137/S0036139995294111](https://doi.org/10.1137/S0036139995294111), main existence theorem for compactly supported $L^p$ initial densities with $p>1$ (not read; unverified).
- M. Cullen and M. Feldman, [*Lagrangian solutions of semigeostrophic equations in physical space*](https://people.math.wisc.edu/~mfeldman2/lpubl/cullen-feldman.pdf), SIAM J. Math. Anal. 37 (2006), 1371–1395, author's copy of 20 April 2005, Theorem 2.1 and (2.13)–(2.16) for [initial data specified by a pressure](semigeostrophic-pressure-existence.md), §2.3 before (2.44) for divergence, Proposition 2.11 and the proof of Proposition 2.15 on p. 16 for the transported density and its norm, and (2.74)–(2.75) for the reverse transport. The theorem there is on $[0,T)$ for arbitrary horizons; the closed interval, pointwise representatives and zero-derivative convention above specify the formal target.
- M. Feldman and A. Tudorascu, [*On Lagrangian solutions for the semi-geostrophic system with singular initial data*](https://people.math.wisc.edu/~mfeldman2/lpubl/semigeo-sing.pdf), SIAM J. Math. Anal. 45 (2013), 1616–1640, author's copy of 8 January 2013, §1, pp. 2–3, (2)–(5) and the paragraphs following (5) and (8), for the Benamou–Brenier density formulation and the inverse map.
