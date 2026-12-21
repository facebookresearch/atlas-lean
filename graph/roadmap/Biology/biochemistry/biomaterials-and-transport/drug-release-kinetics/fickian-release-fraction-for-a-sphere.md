# Fickian release fraction for a sphere in a perfect sink

Let $R>0$ be the radius of the sphere, $D>0$ the constant diffusivity and $c_i>0$ the uniform initial concentration. Let $c$ be any bounded radial solution in the [spherical diffusion model with a perfect sink](radial-diffusion-in-a-sphere-with-a-perfect-sink.md). Write $M_t$ for the cumulative mass released and $M_\infty=4\pi R^3c_i/3$ for the initial mass.

For every $t\ge 0$, the fraction released by time $t$ is

$$
\frac{M_t}{M_\infty}
=1-\frac{6}{\pi^2}\sum_{n=1}^{\infty}\frac{1}{n^2}
\exp\left(-\frac{D n^2\pi^2 t}{R^2}\right).
$$

## Depends on

- [Radial diffusion in a sphere with a perfect sink](radial-diffusion-in-a-sphere-with-a-perfect-sink.md)

## Proof depends on

- [Single-mode solution of the Dirichlet heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)
- [Fejér's theorem](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): uniform approximation at positive times.
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md): stability on positive-time strips.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): initial trace and series limits.

## Expansion

The sine-series representation and uniqueness of the bounded radial concentration with a pointwise initial trace, and the short-time asymptotic expansion of the released fraction.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, “Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems”, *Pharmaceutics* 11(3), 140 (2019), <https://doi.org/10.3390/pharmaceutics11030140>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6471682/>: §2.6.1 Eq. (21) and §2.6.2 Eq. (22) with the surrounding discussion, for the convention $M_t/M_\infty$ and the solid sphere (shell radii $a=0$, $b=R$). The result for every bounded radial solution with the specified initial trace is derived here.
