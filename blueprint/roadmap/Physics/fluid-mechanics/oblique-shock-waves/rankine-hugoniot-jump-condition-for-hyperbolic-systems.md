# Rankine–Hugoniot jump condition for hyperbolic systems of conservation laws

A piecewise-$C^1$ function $\mathbf{U}$ jumping across a smooth hypersurface $\Sigma$ with spatial unit normal $\mathbf{n}$ and normal speed $s$ is a weak solution of $\partial_t\mathbf{U} + \nabla\cdot\mathbf{F}(\mathbf{U}) = \mathbf{0}$ if and only if it solves the PDE smoothly off $\Sigma$ and satisfies $s[\mathbf{U}] = [\mathbf{F}(\mathbf{U})\cdot\mathbf{n}]$ on $\Sigma$.

**Theorem.** Let $\Omega \subseteq \mathbb{R}^d \times (0, T)$ ($d \ge 1$) be open, let $\mathbf{F} : \mathcal{O} \to \mathbb{R}^{m\times d}$ be a $C^1$ flux on an open state domain $\mathcal{O} \subseteq \mathbb{R}^m$, and let $\Sigma \subset \Omega$ be a smooth oriented hypersurface dividing $\Omega$ into two disjoint open regions $\Omega_-$ and $\Omega_+$, with space-time unit normal $(\nu_x, \nu_t)$ pointing from $\Omega_-$ into $\Omega_+$ and spatial normal $\mathbf{n} = \nu_x / |\nu_x|$ ($\nu_x \ne \mathbf{0}$) and normal shock speed $s = -\nu_t / |\nu_x|$. Suppose $\mathbf{U} : \Omega \to \mathcal{O}$ is $C^1$ on each side $\Omega_\pm$ and extends continuously with one-sided limits $\mathbf{U}_\pm$ to $\Sigma$.

Then $\mathbf{U}$ is a distributional (weak) solution of the system of conservation laws

$$
\frac{\partial\mathbf{U}}{\partial t} + \sum_{j=1}^d \frac{\partial\mathbf{F}_j(\mathbf{U})}{\partial x_j} = \mathbf{0},
$$

meaning that for every test function $\boldsymbol{\varphi} \in C_c^\infty(\Omega;\mathbb{R}^m)$,

$$
\iint_\Omega \left(\mathbf{U}\cdot\frac{\partial\boldsymbol{\varphi}}{\partial t} + \sum_{j=1}^d \mathbf{F}_j(\mathbf{U})\cdot\frac{\partial\boldsymbol{\varphi}}{\partial x_j}\right)dx\,dt = 0,
$$

if and only if:

1. $\mathbf{U}$ satisfies the PDE classically on $\Omega_- \cup \Omega_+$; and
2. at every point of $\Sigma$, the **Rankine–Hugoniot jump condition** holds:

$$
s\,\big(\mathbf{U}_+ - \mathbf{U}_-\big) = \big(\mathbf{F}(\mathbf{U}_+) - \mathbf{F}(\mathbf{U}_-)\big)\cdot\mathbf{n}.
$$

Applied to the compressible Euler system $\mathbf{U} = (\rho, \rho\mathbf{u}, \rho E)$ across a stationary shock ($s = 0$), this yields conservation of normal mass flux, normal and tangential momentum flux, and total enthalpy flux across the shock.

## Context

General multidimensional system formulation of Rankine–Hugoniot shock jumps, generalizing the one-dimensional scalar moving-step identity to systems such as the compressible Euler equations.

## Depends on

- [Weak form of a moving step and the Rankine-Hugoniot condition](../scalar-shocks-jump-relations-for-one-dimensional/weak-residual-moving-step-eq-zero-iff.md)

## Proof depends on

- [Weak form of a moving step and the Rankine-Hugoniot condition](../scalar-shocks-jump-relations-for-one-dimensional/weak-residual-moving-step-eq-zero-iff.md)

## Expansion

Split the weak-form integral into $\Omega_-$ and $\Omega_+$ and integrate by parts with the divergence theorem on each side. Testing first with $\boldsymbol{\varphi}$ supported away from $\Sigma$ gives the classical PDE on $\Omega_- \cup \Omega_+$; the remaining boundary integral on $\Sigma$ vanishes for all $\boldsymbol{\varphi} \in C_c^\infty(\Omega)$, forcing $[\mathbf{U}]\nu_t + [\mathbf{F}(\mathbf{U})]\cdot\nu_x = \mathbf{0}$, i.e., $s[\mathbf{U}] = [\mathbf{F}(\mathbf{U})\cdot\mathbf{n}]$.

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed. (AMS Graduate Studies in Mathematics 19, 2010), Section 3.4.1, Theorem 1, [AMS page](https://bookstore.ams.org/gsm-19-r).
- C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed. (Springer, 2016), Section 3.1, [doi.org](https://doi.org/10.1007/978-3-662-49451-6).
