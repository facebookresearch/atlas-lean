# Selberg trace formula for compact quotients

For a unimodular locally compact group $G$, a cocompact discrete subgroup $\Gamma \subset G$, and a test function $f$ satisfying Arthur's condition (1.2), that $R(f)$ is trace-class on $L^2(\Gamma \backslash G)$ with trace given by the integral of its kernel on the diagonal, the spectral trace equals the sum of conjugacy-class volumes times orbital integrals.

Let $G$ be a unimodular locally compact Hausdorff group with bi-invariant Haar measure $dg$, and let $\Gamma \subset G$ be a discrete subgroup such that the quotient $\Gamma \backslash G$ is **compact**. Let $R$ denote the right-regular unitary representation of $G$ on $L^2(\Gamma \backslash G)$, which decomposes discretely with finite multiplicities as

$$L^2(\Gamma \backslash G) \cong \widehat{\bigoplus}_{\pi \in \widehat{G}} m(\pi, \Gamma)\,\mathcal{H}_\pi, \qquad m(\pi, \Gamma) < \infty.$$

For a continuous compactly supported function $f \in C_c(G)$ (for a Lie or adelic group, smooth $f \in C_c^\infty(G)$), the convolution operator $R(f)\varphi(x) = \int_G f(y)\varphi(xy)\,dy$ is an integral operator on $L^2(\Gamma \backslash G)$ with continuous kernel

$$K_f(x, y) = \sum_{\gamma \in \Gamma} f(x^{-1}\gamma y), \qquad x, y \in \Gamma \backslash G.$$

**Theorem (Selberg trace formula for compact quotients).** Suppose $f \in C_c(G)$ satisfies Arthur's condition (1.2): $R(f)$ is of trace class on $L^2(\Gamma \backslash G)$ and $\mathrm{tr}\,R(f) = \int_{\Gamma \backslash G} K_f(x, x)\,dx$ (Arthur notes that this holds for smooth $f$ when $G$ is a Lie group). For each $\Gamma$-conjugacy class $\{\gamma\}_\Gamma$, let $\Gamma_\gamma$ and $G_\gamma$ denote the centralizers of $\gamma$ in $\Gamma$ and $G$, with compatible Haar measures on $G_\gamma$ and $G_\gamma \backslash G$. Then:

1. For every $\gamma \in \Gamma$, the quotient $\Gamma_\gamma \backslash G_\gamma$ is compact of finite volume $\mathrm{vol}(\Gamma_\gamma \backslash G_\gamma) < \infty$, and the orbital integral $\int_{G_\gamma \backslash G} f(x^{-1}\gamma x)\,dx$ converges absolutely.
2. The trace of $R(f)$ satisfies the **Selberg trace formula**

    $$\sum_{\pi \in \widehat{G}} m(\pi, \Gamma)\,\mathrm{Tr} \pi(f) = \sum_{\{\gamma\}_\Gamma} \mathrm{vol}(\Gamma_\gamma \backslash G_\gamma) \int_{G_\gamma \backslash G} f(x^{-1}\gamma x)\,dx,$$

    where both sides converge absolutely.

Specialization to compact hyperbolic surfaces: for $G = \mathrm{PSL}_2(\mathbb{R})$, a torsion-free cocompact lattice $\Gamma$, and a bi-$\mathrm{SO}(2)$-invariant $f$, the identity expresses $\sum_j h(r_j)$ over eigenvalues $\lambda_j = 1/4 + r_j^2$ of the hyperbolic Laplacian in terms of the area of $\Gamma \backslash \mathbb{H}$ and the lengths of primitive closed geodesics. Compactness of $\Gamma \backslash G$ is essential here: non-compact finite-volume quotients have a continuous Eisenstein spectrum and divergent diagonal kernel integrals requiring Arthur's truncation.

## Depends on

- [Discreteness of the cuspidal spectrum](../automorphic-forms-on-reductive-groups/discreteness-of-the-cuspidal-spectrum.md), for discreteness of the spectrum on compact quotients and trace-class convolution operators
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for Haar measures on $G$, $G_\gamma$, and quotient spaces

## Proof depends on

- [Discreteness of the cuspidal spectrum](../automorphic-forms-on-reductive-groups/discreteness-of-the-cuspidal-spectrum.md), for the discrete decomposition of $L^2(\Gamma \backslash G)$ into $\mathcal{H}_\pi$
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for unfolding $\int_{\Gamma \backslash G} K_f(x, x)\,dx$ over $\Gamma$-conjugacy classes via Fubini's theorem

## Sources

- A. Selberg, "Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces with applications to Dirichlet series", J. Indian Math. Soc. (N.S.) 20 (1956), 47–87 ([JIMS](https://www.informaticsjournals.co.in/index.php/jims)).
- J. Arthur, "An introduction to the trace formula", in *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS, 2005, pp. 1–263, §1, pp. 6–12 ([Clay](https://www.claymath.org/publications/harmonic-analysis-the-trace-formula-and-shimura-varieties/)).
- A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis*, 2nd ed., Universitext, Springer, 2014, Chapter 9, Theorem 9.3.2 ([DOI](https://doi.org/10.1007/978-3-319-05792-7)).
