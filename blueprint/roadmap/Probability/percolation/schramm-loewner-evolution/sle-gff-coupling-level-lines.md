# Schramm–Sheffield coupling of $\mathrm{SLE}_4$ as a GFF level line

There exists a coupling of chordal $\mathrm{SLE}_4$ on $\mathbb{H}$ with a continuum GFF having boundary values $-\lambda$ on $\mathbb{R}_-$ and $+\lambda$ on $\mathbb{R}_+$ ($\lambda = \pi/2$ under $\frac{1}{2\pi}\int|\nabla f|^2$) in which $\mathrm{SLE}_4$ is a local-set level line.

Let $\lambda = \pi / 2$ under the Dirichlet normalization $(f, g)_\nabla = \frac{1}{2\pi}\int \nabla f \cdot \nabla g\, dx$ (equivalently $\lambda = \sqrt{\pi / 8}$ under $\int \nabla f \cdot \nabla g\, dx$, as in Schramm–Sheffield). Let $h_0$ be the continuum zero-boundary GFF on $\mathbb{H}$, and let $\mathfrak{h}_0(z) = \lambda (1 - \frac{2}{\pi} \arg z)$ be the bounded harmonic function on $\mathbb{H}$ with boundary values $+\lambda$ on $(0, \infty)$ and $-\lambda$ on $(-\infty, 0)$. Then there exists a unique coupling of the field $h = h_0 + \mathfrak{h}_0$ with a chordal $\mathrm{SLE}_4$ curve $\gamma$ from $0$ to $\infty$ such that:

1. For every stopping time $\tau$ of $\gamma$, conditionally on $\gamma([0, \tau])$, the field $h$ on $\mathbb{H} \setminus \gamma([0, \tau])$ decomposes as an independent zero-boundary GFF plus the harmonic function with boundary values $-\lambda$ on $(-\infty, 0)$ and the left side of $\gamma([0, \tau])$, and $+\lambda$ on $(0, \infty)$ and the right side of $\gamma([0, \tau])$.

2. Moreover, $\gamma$ is almost surely uniquely determined by the field $h$.

## Depends on

- [Conformal invariance and domain Markov property of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-conformal-invariance-and-domain-markov.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Proof depends on

- [Conformal invariance and domain Markov property of the continuum GFF](../../random-fields/gaussian-free-field/continuum-gff-conformal-invariance-and-domain-markov.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Expansion

Decompose the Schramm–Sheffield coupling into three components:
1. **Local sets of the continuum GFF:** define random closed sets $A \subset \overline{D}$ for which the conditional law of $h$ given $(A, h|_A)$ equals $h_{D \setminus A} + \mathfrak{h}_A$.
2. **Martingale coupling identity:** show that for $f_t(z) = \mathfrak{h}_0(g_t(z) - W_t)$, Itô's formula under $W_t = 2 B_t$ ($\kappa = 4$) yields quadratic variation $\langle (f_t, \rho) \rangle_t = \|f_0\|_\nabla^2 - \|f_t\|_\nabla^2$, matching the GFF covariance reduction.
3. **Measurability of the level line:** prove $\gamma$ is $h$-measurable (no extra randomness).

## Sources

- O. Schramm and S. Sheffield, *A contour line of the continuum Gaussian free field*, Probab. Theory Related Fields 157 (2013), 47–80, Theorem 1.1, [Springer](https://doi.org/10.1007/s00440-012-0449-9).
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 2 (level lines of the continuum GFF).
