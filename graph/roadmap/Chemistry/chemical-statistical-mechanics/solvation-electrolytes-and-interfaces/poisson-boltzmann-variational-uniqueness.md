# Variational Existence and Uniqueness for the Poisson-Boltzmann Equation

For a solute in an implicit ionic solvent with bounded, uniformly positive permittivity, the Poisson-Boltzmann energy functional of the potential is strictly convex and coercive, so it has a unique minimizer, and this minimizer is the unique bounded weak solution of the nonlinear Poisson-Boltzmann equation.

Let $\Omega\subset\mathbb{R}^3$ be a bounded Lipschitz domain split into a solute region and a solvent region with indicator function $\chi_s$ of the solvent region (measurable, values in $\{0,1\}$). Let $\varepsilon\in L^\infty(\Omega)$ with $0<\varepsilon_{\min}\leq\varepsilon(x)\leq\varepsilon_{\max}<\infty$, let $\rho_f\in L^2(\Omega)$ be the fixed charge density, and let $g\in H^1(\Omega)\cap L^\infty(\Omega)$ prescribe the boundary values. Let ionic species $j=1,\dots,M$ have bulk concentrations $c_j>0$ and charges $q_j\neq 0$ with $\sum_jq_jc_j=0$, at inverse temperature $\beta=1/(kT)>0$, and set

$$
B(s)=\frac{1}{\beta}\sum_{j=1}^{M}c_j\left(e^{-\beta q_js}-1\right),\qquad s\in\mathbb{R}.
$$

Define on the affine space $g+H^1_0(\Omega)$ the functional, with values in $(-\infty,+\infty]$,

$$
G[\psi]=\int_\Omega\left(\frac{\varepsilon}{2}\lvert\nabla\psi\rvert^2-\rho_f\psi+\chi_sB(\psi)\right)dx.
$$

Then $G$ is strictly convex, bounded below and coercive on $g+H^1_0(\Omega)$, and has a unique minimizer $\psi^{\ast}$. Moreover $\psi^{\ast}\in L^\infty(\Omega)$, and $\psi^{\ast}$ is the unique function in $(g+H^1_0(\Omega))\cap L^\infty(\Omega)$ satisfying, for all $v\in H^1_0(\Omega)$,

$$
\int_\Omega\left(\varepsilon\nabla\psi^{\ast}\cdot\nabla v+\chi_sB'(\psi^{\ast})v\right)dx=\int_\Omega\rho_fv\,dx,
$$

the weak form of $-\nabla\cdot(\varepsilon\nabla\psi)-\chi_s\sum_jq_jc_je^{-\beta q_j\psi}=\rho_f$.

## Context

The Poisson-Boltzmann equation is the standard implicit-solvent model of electrostatic solvation of biomolecules, and its well-posedness and variational structure justify both numerical solvers and the use of the minimal value as an electrostatic free energy.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $B''(s)=\beta\sum_jq_j^2c_je^{-\beta q_js}>0$ and electroneutrality gives $B(0)=B'(0)=0$, $B$ is strictly convex and nonnegative. The Dirichlet term with the Poincare inequality on $H^1_0(\Omega)$ gives coercivity and strict convexity, and Fatou's lemma gives weak lower semicontinuity of the $B$ term, so the direct method yields a unique minimizer. Boundedness follows from Stampacchia truncation: the linear problem with $\rho_f\in L^2\subset L^{q}$, $q>3/2$, has a bounded solution, and the monotone nonlinearity allows comparison with truncations at large levels. With $\psi^{\ast}$ bounded, one can differentiate $G$ in all directions of $H^1_0$, giving the weak equation, and uniqueness of bounded weak solutions follows by testing the difference of two solutions against itself and using monotonicity of $B'$. Prerequisites are the direct method in Sobolev spaces, the Poincare inequality, Stampacchia's $L^\infty$ estimate for divergence-form operators with bounded measurable coefficients, and the trace theory for Lipschitz domains.

## Sources

- B. Li, Minimization of electrostatic free energy and the Poisson-Boltzmann equation for molecular solvation with implicit solvent, SIAM J. Math. Anal. 40 (2009) 2536-2566. [doi:10.1137/080712350](https://doi.org/10.1137/080712350)
