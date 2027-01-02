# Testing the manifold hypothesis

Whether data are well fit by a low-dimensional compact manifold of bounded volume and reach can be tested from samples, with a sample complexity independent of the ambient dimension.

**Theorem (Fefferman–Mitter–Narayanan).** Let $\mathcal H$ be a separable Hilbert space with unit ball $B_{\mathcal H}$, and $\mathcal P$ a probability distribution on $B_{\mathcal H}$. For $d\in\mathbb N$, $V>0$ and $0<\tau<1$, let $\mathcal G(d,V,\tau)$ be the family of compact boundaryless $d$-dimensional $C^2$ submanifolds of $B_{\mathcal H}$ with volume at most $V$ and reach at least $\tau$, and let $\mathcal L(M,\mathcal P)=\int d(x,M)^2\,d\mathcal P(x)$.

1. (sample complexity) Let $U_{\mathcal G}(1/r)=CV\big(\tau^{-d}+(\tau r)^{-d/2}\big)$ and

$$
s_{\mathcal G}(\varepsilon,\delta)=C\Big(\frac{U_{\mathcal G}(1/\varepsilon)}{\varepsilon^2}\log^4\frac{U_{\mathcal G}(1/\varepsilon)}{\varepsilon}+\frac1{\varepsilon^2}\log\frac1\delta\Big),
$$

with $C$ depending only on $d$. If $s\ge s_{\mathcal G}(\varepsilon,\delta)$ i.i.d. points are drawn from $\mathcal P$ and $M_{\mathrm{erm}}\in\mathcal G(d,V,\tau)$ minimizes the empirical squared loss up to $\varepsilon/2$, then $\mathcal L(M_{\mathrm{erm}},\mathcal P)<\inf_{M\in\mathcal G(d,V,\tau)}\mathcal L(M,\mathcal P)+\varepsilon$ with probability at least $1-\delta$.
2. (test) Given access to the samples through an oracle returning inner products $\langle v,w\rangle$, there is an algorithm using of order $\big(N_p\ln^4N_p+\ln\delta^{-1}\big)/\varepsilon^2$ samples, with $N_p=V\big(\tau^{-d}+(\varepsilon\tau)^{-d/2}\big)$, $O(n^2)$ oracle calls and $\exp(C\frac{V}{\tau^d}n\ln\tau^{-1})$ arithmetic operations, that with probability at least $1-\delta$ correctly reports one of the two (not mutually exclusive) alternatives: (i) there is $M\in\mathcal G(d,CV,\tau/C)$ with $\mathcal L(M,\mathcal P)\le C\varepsilon$; (ii) there is no $M\in\mathcal G(d,V/C,C\tau)$ with $\mathcal L(M,\mathcal P)\le\varepsilon/C$. Neither bound depends on $\mathcal H$.

The construction of an output manifold from a good fit is carried out separately in the source's later sections.

## Expansion


The tangent graph and net-size bound explain how reach controls local geometry and how the volume bound limits the number of net points. The remaining statistical steps are to use finite approximations to compare squared losses and to prove uniform convergence for the resulting $k$-means losses, using random projection, the Sauer–Shelah lemma, and a Dudley-type entropy integral. The algorithmic argument still needs the construction of disc bundles from cylinder packets, the optimization over local jets, and the gluing of local sections by a partition of unity.

## Depends on

None.

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)
- [Manifold net size under a lower reach bound](manifold-net-size-under-a-lower-reach-bound.md)

## Sources

- C. Fefferman, S. Mitter and H. Narayanan, *Testing the manifold hypothesis*, Journal of the American Mathematical Society 29(4) (2016), Definitions 3–4, Theorem 1 and the test of Section 1. <https://doi.org/10.1090/jams/852>
