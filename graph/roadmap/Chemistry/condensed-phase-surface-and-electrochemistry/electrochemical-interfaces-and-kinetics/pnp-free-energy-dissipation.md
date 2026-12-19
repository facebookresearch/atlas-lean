# Poisson–Nernst–Planck Global Existence and Free-Energy Dissipation

For the two-species Poisson–Nernst–Planck (Debye) system on a bounded planar domain with no-flux boundary conditions, nonnegative finite-entropy data generate global nonnegative mass-conserving solutions whose free energy decreases, and the solutions converge to the unique Poisson–Boltzmann equilibrium.

Let $\Omega\subset\mathbb{R}^2$ be a bounded domain with smooth boundary and outward normal $\nu$, let $\varepsilon>0$, $D_1,D_2>0$, and charges $z_1=1$, $z_2=-1$. Consider, for $t>0$,

$$
\partial_t c_i=\nabla\cdot\big(D_i(\nabla c_i+z_ic_i\nabla\phi)\big)\ (i=1,2),\qquad -\varepsilon\Delta\phi=c_1-c_2\quad\text{in }\Omega,
$$

with $(\nabla c_i+z_ic_i\nabla\phi)\cdot\nu=0$ and $\nabla\phi\cdot\nu=0$ on $\partial\Omega$, $\int_\Omega\phi=0$, and initial data $c_i(\cdot,0)=c_i^0\ge0$ with $c_i^0\ln c_i^0\in L^1(\Omega)$, $\int_\Omega c_1^0=\int_\Omega c_2^0=M>0$ (the compatibility condition for the Neumann problem). Define

$$
F(t)=\sum_{i=1}^2\int_\Omega c_i(\ln c_i-1)\,dx+\frac{\varepsilon}{2}\int_\Omega|\nabla\phi|^2\,dx.
$$

Then there is a global weak solution with $c_i\ge0$, $\int_\Omega c_i(\cdot,t)=M$ for all $t\ge0$, such that for all $0\le s<t$

$$
F(t)+\sum_{i=1}^2\int_s^t\!\!\int_\Omega D_i c_i\,|\nabla(\ln c_i+z_i\phi)|^2\,dx\,d\tau\le F(s),
$$

with equality for smooth positive solutions, so that $dF/dt=-\sum_iD_i\int_\Omega c_i|\nabla(\ln c_i+z_i\phi)|^2\le0$. The problem $c_i=Me^{-z_i\phi}/\int_\Omega e^{-z_i\phi}$, $-\varepsilon\Delta\phi=c_1-c_2$ with the same boundary and normalization conditions has a unique solution $(c_1^\infty,c_2^\infty,\phi^\infty)$, the unique minimizer of $F$ among nonnegative densities of masses $M$, and $c_i(\cdot,t)\to c_i^\infty$ in $L^1(\Omega)$ as $t\to\infty$.

## Context

The Debye system is the basic mean-field model of ion transport in electrolytes and semiconductors; its free-energy (entropy) structure is the mechanism behind relaxation to Poisson–Boltzmann double layers.

## Depends on

None.

## Proof depends on

None.

## Expansion

The dissipation identity follows by testing the $i$-th equation with $\ln c_i+z_i\phi$: the entropy part gives $\frac{d}{dt}\int c_i(\ln c_i-1)$, and since $\varepsilon\Delta\partial_t\phi=-\partial_t(c_1-c_2)$ with Neumann data, $\sum_i z_i\int\phi\,\partial_tc_i=\frac{d}{dt}\frac{\varepsilon}{2}\int|\nabla\phi|^2$; the no-flux conditions remove all boundary terms. Global existence is obtained from a regularized or time-discretized problem, a priori bounds from the free energy (which, in two dimensions, controls $c_i\ln c_i$ and $\nabla\phi$ and yields $L^p$ bounds by a Moser-type iteration), and compactness. Uniqueness of the equilibrium uses strict convexity of $F$ on the mass-constrained set, since $\phi$ depends linearly on $c_1-c_2$ and the field energy is a nonnegative quadratic form; any steady state has zero dissipation, hence $\ln c_i+z_i\phi$ is constant, hence it is a critical point and therefore the minimizer. Convergence follows from LaSalle's invariance principle applied to the bounded monotone Lyapunov functional $F$ together with compactness of the trajectory in $L^1$. Prerequisites: weak-solution theory for parabolic–elliptic systems, the entropy lower bound via the logarithmic Sobolev or Csiszár–Kullback inequality, and the convexity argument on the constrained density space.

## Sources

- [P. Biler, W. Hebisch, T. Nadzieja, The Debye system: existence and large time behavior of solutions, Nonlinear Anal. 23 (1994) 1189–1209](https://doi.org/10.1016/0362-546X%2894%2990101-5)
- [J. W. Jerome, Analysis of Charge Transport, Springer (1996), Ch. 3](https://doi.org/10.1007/978-3-642-79987-7)
