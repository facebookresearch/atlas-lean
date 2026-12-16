# Subcritical global existence below 8pi via logarithmic HLS

When the initial mass of the whole-plane two-dimensional parabolic–elliptic Keller–Segel system is strictly subcritical ($M < 8\pi / \chi$), the sharp logarithmic Hardy–Littlewood–Sobolev inequality bounds the free energy from below, yielding an a priori entropy estimate and global-in-time free-energy weak solutions.

**Setting.** Let $\chi > 0$ and let $u_0 \in L^1_+(\mathbb{R}^2)$ be a nonnegative initial density with total mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx$ satisfying finite second moment and finite entropy:

$$\int_{\mathbb{R}^2} \bigl(1 + |x|^2 + |\ln u_0(x)|\bigr)\, u_0(x)\, dx < \infty.$$

**Theorem (Dolbeault–Perthame subcritical global existence).** If $0 < M < 8\pi / \chi$, then the whole-plane 2D parabolic–elliptic PKS system admits a global-in-time nonnegative weak free-energy solution conserving total mass $M$ and satisfying $\mathcal{F}[u(t)] \le \mathcal{F}[u_0]$ for almost every $t > 0$, with

$$(1 + |x|^2 + |\ln u|)\, u \in L^\infty_{\mathrm{loc}}\bigl([0, \infty); L^1(\mathbb{R}^2)\bigr).$$

The strict factor $(1 - \chi M / (8\pi)) > 0$ in front of the entropy integral $\int u \ln u\, dx$ follows from the $2/M$ interaction coefficient in the sharp Carlen–Loss logarithmic Hardy–Littlewood–Sobolev inequality on $\mathbb{R}^2$ and collapses precisely at the critical mass $M = 8\pi / \chi$.

## Depends on

- [Mass conservation and free-energy dissipation in Keller–Segel](keller-segel-mass-conservation-and-free-energy.md)
- [Two-dimensional Keller–Segel virial identity](keller-segel-two-dimensional-virial-identity.md)

## Proof depends on

- [Mass conservation and free-energy dissipation in Keller–Segel](keller-segel-mass-conservation-and-free-energy.md)
- [Two-dimensional Keller–Segel virial identity](keller-segel-two-dimensional-virial-identity.md)

## Expansion

Decompose into four self-contained sub-results:

1. Sharp Carlen–Loss two-dimensional logarithmic Hardy–Littlewood–Sobolev inequality for $f \in L^1_+(\mathbb{R}^2)$ with $\int f = M$:

$$\int_{\mathbb{R}^2} f \ln f\, dx + \frac{2}{M} \iint_{\mathbb{R}^2 \times \mathbb{R}^2} f(x)\, f(y)\, \ln|x - y|\, dx\, dy \ge M(\ln M - 1 - \ln\pi).$$

2. A priori lower bound on the Keller–Segel free energy $\mathcal{F}[u]$ controlling $(1 - \chi M / (8\pi)) \int u \ln_+ u\, dx$ in terms of $\mathcal{F}[u_0]$ and the linear-in-time second moment $I(t)$.
3. Uniform $L^p$ hypercontractivity / equi-integrability estimate via the Dunford–Pettis criterion for regularized approximations.
4. Passage to the limit in the weak distributional formulation on $[0, T]$ for every $T > 0$.

## Sources

- E. Carlen and M. Loss, "Competing symmetries, the logarithmic HLS inequality and Onofri's inequality on $S^n$", *Geometric and Functional Analysis* 2(1) (1992), 90–104, Theorem 2. <https://doi.org/10.1007/bf01895706>
- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", *Electronic Journal of Differential Equations* 2006(44) (2006), 1–33, Theorem 1.1. <https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf>
- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616 (subcritical global existence below $8\pi$). <https://doi.org/10.1016/j.crma.2004.08.011>
