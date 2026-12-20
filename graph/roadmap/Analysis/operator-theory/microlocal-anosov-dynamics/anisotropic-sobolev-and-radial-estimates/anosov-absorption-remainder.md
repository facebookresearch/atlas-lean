# Smoothing remainder for removal of Anosov absorption

Let $Q=Q(h)$ be the absorbing operator of the [semiclassical Anosov family](semiclassical-absorption-for-anosov-lifts.md) on the closed manifold $M$, and let $Q(h)^*$ denote its formal adjoint for the fixed density and Hermitian metric on $\mathcal E$. In particular $\mathrm{WF}_h(Q)$ is disjoint from fiber infinity. Write $H^r=H^r(M;\mathcal E)$ for the ordinary Sobolev spaces.

**Lemma.** For each sufficiently small fixed $h>0$ and every real $N>0$, both $Q(h)$ and $Q(h)^*$ are smoothing, with

$$
\|Q(h)w\|_{H^N}+\|Q(h)^*w\|_{H^N}
\le C_{h,N}\|w\|_{H^{-N}}\qquad(w\in H^{-N}).
$$

For removal of absorption at order $s>0$, the remainder bound required for every $N>s$ and $w\in H^{-N}$ is

$$
\|Q(h)w\|_{H^{sG}}+\|Q(h)^*w\|_{H^{-sG}}
\le C_{h,N,s,G}\|w\|_{H^{-N}},
$$

where $G=G_m$ is a Faure–Sjöstrand escape function with $-1\le m\le 1$. Neither constant is required to be uniform as $h\to 0$.

## Depends on

- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)
- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)

## Proof depends on

- [Smoothing operators and global elliptic parametrices on compact manifolds](../../elliptic-pseudodifferential-operators/smoothing-operators-and-global-elliptic-parametrix-on-compact-manifolds.md)
- [Sobolev mapping property of pseudodifferential operators](../../pseudodifferential-calculus/sobolev-boundedness-of-pseudodifferential-operators.md)
- [Faure–Sjöstrand anisotropic Sobolev spaces](anisotropic-sobolev-space-faure-sjostrand.md)
- [Duality and compact inclusions of anisotropic Sobolev spaces](dual-anisotropic-sobolev-pairing.md)

## Sources

- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, [authors' version 1.0, August 19, 2022](https://math.mit.edu/~dyatlov/res/res_final.pdf), (E.1.52), Proposition E.22, (E.2.6) and the mapping property after Definition E.28 (compact microlocal support and Sobolev bounds) (not read; unverified).
- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §3.1, adjoints and operator wavefront sets on bundles; (4.2), (4.10) and §4.3 immediately before (4.39) (inclusions and smoothing of $Q$).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Annales de l'ENS 49 (2016), 543–577, [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), §3.1 following (3.4) (Sobolev inclusions) and §C.2 (bundle calculus).
