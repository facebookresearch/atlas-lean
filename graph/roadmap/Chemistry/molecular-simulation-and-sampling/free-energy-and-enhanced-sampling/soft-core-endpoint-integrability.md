# Soft-Core Potentials Remove Thermodynamic Integration End-Point Singularities

With linear coupling of a Lennard-Jones interaction, the thermodynamic integration integrand diverges like $\lambda^{-3/4}$ as the particle is decoupled, whereas a soft-core interaction makes the integrand bounded on the whole coupling interval.

Let $\varepsilon,\sigma,R>0$ with $R>\sigma$, $\beta>0$, and $u(r)=4\varepsilon\big((\sigma/r)^{12}-(\sigma/r)^6\big)$. Consider one solute at the origin of $\mathbb{R}^3$ and one solvent particle at $x$ in the ball $B_R$, and for a coupling energy $U(\lambda,r)$, $\lambda\in[0,1]$, let $\langle\cdot\rangle_\lambda$ be the average with density proportional to $e^{-\beta U(\lambda,|x|)}$ on $B_R$, and $\lambda\mapsto\langle\partial_\lambda U\rangle_\lambda$ the thermodynamic integration integrand.

(a) Linear coupling. For $U(\lambda,r)=\lambda u(r)$,

$$
\lim_{\lambda\to0^+}\lambda^{3/4}\left\langle\partial_\lambda U\right\rangle_\lambda=\frac{\Gamma(3/4)\,(4\varepsilon)^{1/4}\sigma^3}{4R^3\beta^{3/4}}\in(0,\infty),
$$

so the integrand is unbounded near $\lambda=0$, though integrable, and $\langle(\partial_\lambda U)^2\rangle_\lambda$ is not integrable on $(0,1)$.

(b) Soft core. Let $n,m\ge1$, $\alpha>0$, $s(\lambda,r)=\alpha\sigma^6(1-\lambda)^m+r^6$ and

$$
U(\lambda,r)=4\varepsilon\lambda^n\left(\frac{\sigma^{12}}{s(\lambda,r)^2}-\frac{\sigma^6}{s(\lambda,r)}\right),
$$

so that $U(0,\cdot)=0$ and $U(1,\cdot)=u$. Then for every $\lambda_0\in(0,1)$, $\partial_\lambda U$ is bounded on $[0,\lambda_0]\times(0,R]$, and $\lambda\mapsto\langle\partial_\lambda U\rangle_\lambda$ is bounded and continuous on the closed interval $[0,1]$.

## Context

Alchemical free energies of solvation and binding require creating or annihilating atoms; the end-point singularity of linear coupling makes quadrature unstable, and soft-core potentials are the standard remedy used in all major simulation packages.

## Depends on

- [Kirkwood Thermodynamic Integration Identity](kirkwood-thermodynamic-integration.md)

## Proof depends on

None.

## Expansion

For (a), $\langle u\rangle_\lambda$ is a ratio whose denominator tends to the volume $4\pi R^3/3$ by dominated convergence, since $e^{-\beta\lambda u}\le e^{\beta\varepsilon}$. In the numerator, the repulsive term near $r=0$ is rescaled by $r=b^{1/12}y$ with $b=4\beta\lambda\varepsilon\sigma^{12}$, giving $(\pi/3)\Gamma(3/4)(4\varepsilon)^{1/4}\sigma^3\beta^{-3/4}\lambda^{-3/4}$ via $\int_0^\infty y^{-10}e^{-y^{-12}}dy=\Gamma(3/4)/12$; the attractive term and the region away from the origin contribute $O(\lambda^{-1/4})$. The second moment scales like $\lambda^{-7/4}$ by the same rescaling. For (b), $s\ge\alpha\sigma^6(1-\lambda_0)^m>0$ on $[0,\lambda_0]$ bounds $U$ and $\partial_\lambda U$; near $\lambda=1$, $|\partial_\lambda U|\le C(s^{-2}+s^{-1})$ while $e^{-\beta U}\le C'e^{-c\,s^{-2}}$ for small $s$, so the integrand of the average is uniformly bounded and dominated convergence gives continuity. The prerequisites are dominated convergence, the Gamma integral, and elementary bounds on rational functions of $s$.

## Sources

- T. C. Beutler, A. E. Mark, R. C. van Schaik, P. R. Gerber, W. F. van Gunsteren, Avoiding singularities and numerical instabilities in free energy calculations based on molecular simulations, Chem. Phys. Lett. 222 (1994) 529-539. [doi:10.1016/0009-2614(94)00397-1](https://doi.org/10.1016/0009-2614%2894%2900397-1)
