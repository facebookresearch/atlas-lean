# Low-regularity well-posedness for nonlinear Schrödinger equations

The Cauchy problem for the power-type nonlinear Schrödinger equation is locally well-posed in subcritical $H^s(\mathbb{R}^d)$ and globally well-posed in $L^2(\mathbb{T})$ for the periodic cubic equation via Strichartz and $X^{s,b}$ contraction.

Consider the nonlinear Schrödinger Cauchy problem

$$i \partial_t u + \Delta u = \sigma |u|^{p-1} u, \qquad u(0, \cdot) = u_0,$$

with sign $\sigma \in \{-1, +1\}$ and odd integer $p \ge 3$ (or general $p > 1$ with sufficient regularity for the nonlinearity).

1. **Euclidean subcritical local well-posedness:** On $\mathbb{R}^d$ ($d \ge 1$), set the scaling-critical regularity $s_c = \frac{d}{2} - \frac{2}{p-1}$. For every $s \ge 0$ with $s > s_c$ (assuming $p$ is an odd integer, or $\lceil s \rceil < p$), the Cauchy problem is locally well-posed in $H^s(\mathbb{R}^d)$: for every $u_0 \in H^s(\mathbb{R}^d)$ there exist $T = T(\|u_0\|_{H^s}) > 0$ and a unique mild solution $u \in C([-T, T]; H^s(\mathbb{R}^d))$ belonging to $L^q_t([-T, T]; W^{s, r}_x(\mathbb{R}^d))$ for every sharp Schrödinger-admissible $(q, r)$, depending continuously on $u_0$, with conserved $L^2$ mass $\|u(t)\|_{L^2} = \|u_0\|_{L^2}$.

2. **Periodic 1D cubic global well-posedness (Bourgain):** On $\mathbb{T}$ with $p = 3$ and $s = 0$, the Cauchy problem is globally well-posed in $L^2(\mathbb{T})$.

## Depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)

## Proof depends on

- [Bourgain Fourier restriction norm space $X^{s,b}$](bourgain-xsb-space.md)
- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)
- [Embedding, Duhamel, and transference estimates in $X^{s,b}$ spaces](bourgain-xsb-embedding-and-duhamel-estimate.md)
- [Strichartz estimates for Schrödinger, wave, and Airy equations](schrodinger-wave-airy-strichartz-estimates.md)
- [Periodic Schrödinger Strichartz estimate on the torus](periodic-schrodinger-strichartz-estimate.md)

## Expansion

Derived proof route for clause 2, not stated in the sources (it follows from Tao's Proposition 2.13 and Lemma 2.11): the periodic $L^4_{t,x}$ Strichartz estimate gives, for $b > 1/2$ sufficiently close to $1/2$ and some $\delta > 0$,

$$\||u|^2 u\|_{X^{0, b-1}([-T, T])} \lesssim T^\delta \|u\|_{X^{0, b}([-T, T])}^3,$$

closing contraction on a time interval depending only on $\|u_0\|_{L^2(\mathbb{T})}$, and $L^2$-mass conservation iterates the solution to all $t \in \mathbb{R}$.

## Sources

- T. Cazenave and F. B. Weissler, *The Cauchy problem for the critical nonlinear Schrödinger equation in $H^s$*, Nonlinear Anal. 14(10) (1990), 807–836, [DOI: 10.1016/0362-546x(90)90023-a](https://doi.org/10.1016/0362-546x(90)90023-a).
- J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and applications to nonlinear evolution equations, Part I: Schrödinger equations*, Geom. Funct. Anal. 3(2) (1993), 107–156, Theorems 1 and 2, [DOI: 10.1007/bf01896020](https://doi.org/10.1007/bf01896020).
- T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, AMS CBMS 106 (2006), §3.3, [DOI: 10.1090/cbms/106](https://doi.org/10.1090/cbms/106).
