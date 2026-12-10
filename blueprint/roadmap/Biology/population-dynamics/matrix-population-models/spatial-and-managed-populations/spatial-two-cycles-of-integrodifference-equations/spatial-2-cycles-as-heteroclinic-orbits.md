# Spatial 2-cycles as heteroclinic orbits

This page recasts spatial 2-cycles of an integrodifference equation with the Laplace dispersal kernel in terms of a four-dimensional first-order system of ordinary differential equations, and asks which orbits of that system give spatial 2-cycles.

**Setting.** Let $F\in C^2(\mathbb{R})$ be a growth map $F:\mathbb{R}\to\mathbb{R}$ and consider the integrodifference equation

$$N_{t+1}(x)=QN_t=\int_{\mathbb{R}}K(x-y)\,F(N_t(y))\,dy$$

with the Laplace dispersal kernel $K(u)=\tfrac{\sigma}{2}e^{-\sigma|u|}$, $\sigma>0$. Suppose the non-spatial map $n\mapsto F(n)$ has a 2-cycle $\{n_-,n_+\}$, that is $F(n_-)=n_+$ and $F(n_+)=n_-$, with $n_-<n_+$ and $0<F'(n_-)F'(n_+)<1$ (the source's standing assumptions). A *spatial 2-cycle* is a pair of functions $N,M:\mathbb{R}\to\mathbb{R}$ with

$$\lim_{x\to\pm\infty}N(x)=n_\pm,\qquad \lim_{x\to\pm\infty}M(x)=n_\mp,\qquad N=Q[M],\quad M=Q[N].$$

In the system below the independent variable $t$ stands for the spatial variable $x$, and a dot denotes $d/dt$. The points $\tilde x^{(-)}=(n_-,0,n_+,0)$ and $\tilde x^{(+)}=(n_+,0,n_-,0)$ are equilibria of that system, and a heteroclinic orbit between them is a solution that tends to $\tilde x^{(-)}$ as $t\to-\infty$ and to $\tilde x^{(+)}$ as $t\to+\infty$.

**Theorem.** With $u=\dot N$, $v=\dot M$, any solution $(N,u,M,v)$ of the first-order system $\dot N=u$, $\dot u=\sigma^2(N-F(M))$, $\dot M=v$, $\dot v=\sigma^2(M-F(N))$ with $u,v\to0$, $N\to n_\pm$ and $M\to n_\mp$ as $t\to\pm\infty$ is a spatial 2-cycle. Spatial 2-cycles are therefore heteroclinic orbits between the equilibria $\tilde x^{(\mp)}=(n_\mp,0,n_\pm,0)$.

## Expansion

Limits at $\pm\infty$ together with vanishing derivatives give the boundary conditions of a heteroclinic orbit. The linearization at $\tilde x^{(+)}$ has eigenvalues $\pm\sigma\sqrt{1\pm\sqrt{F'(n_-)F'(n_+)}}$ (the source's Lemma 2.7), so when $0<F'(n_-)F'(n_+)<1$ both equilibria are hyperbolic with two-dimensional stable and unstable manifolds, which is the transversality setting used for computer-assisted proofs.

## Sources

- K. Church, K. Constantineau, J.-P. Lessard, "Spatially inhomogeneous two-cycles in an integrodifference equation", *SIAM Journal on Applied Dynamical Systems* 25(4) (2026), 2686–2736, Theorem 2.2 (Section 2.1), <https://doi.org/10.1137/25m1814347> (preprint arXiv:2510.21134).
