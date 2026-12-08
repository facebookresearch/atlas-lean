# One-cut regular equilibrium density and spectral curve

For a real-analytic (or sufficiently smooth) confining potential $V$ on $\mathbb{R}$ in the one-cut regular regime, the equilibrium measure $\mu_V$ is supported on a single interval $[a, b]$ with square-root edge density $\frac{1}{2\pi} h(x)\sqrt{(b - x)(x - a)}$ and strictly positive $h$ on $[a, b]$.

Let $V : \mathbb{R} \to \mathbb{R}$ be a $C^4$ (or real-analytic) admissible confining potential such that the equilibrium measure $\mu_V$ is supported on a single compact interval $S_V = [a, b]$ with $a < b$ (**one-cut regime**). Let $m_V(z) := \int_a^b (x - z)^{-1}\, d\mu_V(x)$ denote the Stieltjes transform of $\mu_V$ on $\mathbb{C} \setminus [a, b]$.

1. **Singular integral equation and density formula:** Differentiating the Frostman identity $U_{\mu_V}(x) + \frac{1}{2}V(x) = c_V$ on $(a, b)$ gives the Cauchy principal-value equation

    $$
    \mathrm{p.v.} \int_a^b \frac{d\mu_V(y)}{x - y} = \frac{1}{2} V'(x), \qquad x \in (a, b).
    $$

    Inverting this Tricomi integral equation yields an explicit density $\mu_V(dx) = \rho_V(x)\, \mathbf{1}_{[a, b]}(x)\, dx$ with

    $$
    \rho_V(x) = \frac{1}{2\pi} h(x) \sqrt{(b - x)(x - a)}, \qquad h(x) := \frac{1}{\pi} \int_a^b \frac{V'(x) - V'(y)}{x - y} \frac{dy}{\sqrt{(b - y)(y - a)}}.
    $$

    The endpoints $a < b$ satisfy the two moment conditions $\int_a^b \frac{V'(y)}{\sqrt{(b - y)(y - a)}}\, dy = 0$ and $\int_a^b \frac{y V'(y)}{\sqrt{(b - y)(y - a)}}\, dy = 2\pi$.

2. **Regularity and quadratic spectral curve:** The potential $V$ is **one-cut regular** if $h(x) > 0$ for all $x \in [a, b]$ (non-vanishing interior density and square-root edge decay) and the strict Frostman inequality $U_{\mu_V}(x) + \frac{1}{2}V(x) > c_V$ holds for all $x \in \mathbb{R} \setminus [a, b]$. When $V$ is a polynomial, $m_V(z)$ satisfies the quadratic equation $m_V(z)^2 + V'(z) m_V(z) + P_V(z) = 0$ with $P_V(z) := \int_a^b \frac{V'(z) - V'(x)}{z - x}\, d\mu_V(x)$.

## Depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Weighted logarithmic energy and equilibrium measure](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Stieltjes inversion formula](../spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)

## Sources

- K. Johansson, *On fluctuations of eigenvalues of random Hermitian matrices*, Duke Math. J. 91 (1998), no. 1, 151–204, [DOI](https://doi.org/10.1215/S0012-7094-98-09108-6), Section 2, equations (2.10)–(2.15).
- E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren der mathematischen Wissenschaften 316, Springer (1997), [Springer](https://doi.org/10.1007/978-3-662-03329-6), Chapter IV, Theorem 1.11 and Theorem 3.1.
- P. Bourgade, L. Erdős, and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752), Section 2.1.
