# Exactness of the Local Density Approximation for Slowly Varying Densities

For densities of the form $\rho(x/N^{1/3})$ with $N$ electrons, the Levy-Lieb indirect energy per electron converges, as $N\to\infty$, to the local density approximation built from the energy per unit volume of the uniform electron gas.

Let $\rho\ge0$ on $\mathbb R^3$ with $\int\rho=1$ and $\sqrt\rho\in C_c^\infty(\mathbb R^3)$, and for integers $N\ge1$ set $\rho_N(x)=\rho(N^{-1/3}x)$, so $\int\rho_N=N$. Let $F_{LL}[\rho_N]$ be the Levy-Lieb functional, the infimum of $\langle\Psi|\sum_i(-\tfrac12\Delta_i)+\sum_{i<j}|x_i-x_j|^{-1}|\Psi\rangle$ over normalized antisymmetric $N$-electron wavefunctions of spin-$\tfrac12$ particles with density $\rho_N$, and let $D(f,g)=\tfrac12\iint f(x)g(y)|x-y|^{-1}dx\,dy$. Define the indirect energy $E_{\mathrm{ind}}[\rho_N]=F_{LL}[\rho_N]-D(\rho_N,\rho_N)$. For $r\ge0$ let $e_{\mathrm{UEG}}(r)$ be the ground-state energy per unit volume of the spin-unpolarized uniform electron gas (jellium, with its neutralizing background removing the electrostatic energy) at density $r$, defined as a thermodynamic limit, so that $e_{\mathrm{UEG}}(r)=c_{TF}r^{5/3}-c_Dr^{4/3}+\dots$ at high density with $c_{TF}=\tfrac{3}{10}(3\pi^2)^{2/3}$ and $c_D=\tfrac34(3/\pi)^{1/3}$.

**Theorem.**

$$
\lim_{N\to\infty}\frac{1}{N}\Big(F_{LL}[\rho_N]-D(\rho_N,\rho_N)\Big)=\int_{\mathbb R^3}e_{\mathrm{UEG}}\big(\rho(x)\big)\,dx .
$$

Equivalently $E_{\mathrm{ind}}[\rho_N]=\int e_{\mathrm{UEG}}(\rho_N(x))\,dx+o(N)$, the local density approximation being asymptotically exact in this slowly varying regime, in which $\int|\nabla\sqrt{\rho_N}|^2=N^{1/3}\int|\nabla\sqrt\rho|^2$ is of lower order than $N$.

## Context

The local density approximation is the historical starting point of practical density functional theory; this theorem shows it is the exact leading behavior of the universal functional for slowly varying densities, justifying the uniform electron gas as the reference system of functional design.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof partitions space into cubes of side $\ell$ with $1\ll\ell\ll N^{1/3}$, on which $\rho_N$ is nearly constant. For the upper bound, one places near-optimal jellium-type trial states in each cube, adjusted to reproduce the exact density, and controls the interaction between cubes by screening and Coulomb multipole estimates. For the lower bound, the Graf-Schenker or Lieb-Narnhofer decomposition of the Coulomb potential into averaged tetrahedron or cube contributions localizes the energy, and a density-only lower bound such as the Lieb-Oxford inequality controls error terms. The resulting quantitative estimate bounds the error by an arbitrarily small multiple of $\int\rho_N^{4/3}$ plus gradient terms in $\sqrt{\rho_N}$, which are $o(N)$ after scaling. Prerequisites are existence of the jellium thermodynamic limit, the Graf-Schenker inequality, the Lieb-Oxford bound, and localization of kinetic energy with partitions of unity.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, The local density approximation in density functional theory, Pure Appl. Anal. 2 (2020) 35-73. [doi:10.2140/paa.2020.2.35](https://doi.org/10.2140/paa.2020.2.35)
