# Lorenz 1963 convection system and pitchfork–Hopf bifurcation thresholds

For the Lorenz 1963 three-mode convection equations with positive parameters, the conductive state is globally asymptotically stable up to the critical Rayleigh ratio $r = 1$, where a supercritical pitchfork creates two convecting equilibria that remain linearly stable up to an explicit Hopf threshold.

Let $\sigma > 0$ (Prandtl number), $b > 0$ (geometric factor) and $r > 0$ (Rayleigh number divided by its critical value). The Lorenz 1963 system is the Galerkin truncation of two-dimensional Rayleigh–Bénard convection

$$
\dot{x} = \sigma(y - x), \qquad \dot{y} = r x - y - x z, \qquad \dot{z} = x y - b z,
$$

where $x$ measures the convective overturning and $y$, $z$ the horizontal and vertical temperature departures from the conductive profile. It is invariant under $(x, y, z) \mapsto (-x, -y, z)$.

**Theorem.** The following hold.

**1. Equilibria.** The origin is an equilibrium for every $r > 0$; for $r > 1$ there are also $C_\pm = \bigl(\pm\sqrt{b(r - 1)}, \pm\sqrt{b(r - 1)}, r - 1\bigr)$; for $r \le 1$ the origin is the only equilibrium.

**2. Global stability of conduction.** For $0 < r \le 1$ the origin is globally asymptotically stable, with Lyapunov function $V = x^2/\sigma + y^2 + z^2$.

**3. Supercritical pitchfork at $r = 1$.** For $r > 1$ the origin is a saddle with exactly one positive eigenvalue. On a centre manifold at $r = 1$, in the coordinate $x$, the reduced equation begins $\dot{x} = \frac{\sigma}{\sigma + 1}(r - 1)\,x - \frac{\sigma}{b(\sigma + 1)}\,x^3$, so the equilibria $C_\pm$, with $x^2 = b(r - 1)$, branch off for $r > 1$, and they are linearly stable for $r > 1$ close to $1$.

**4. Hopf threshold.** If $\sigma \le b + 1$, then $C_\pm$ are linearly stable for every $r > 1$. If $\sigma > b + 1$, then $C_\pm$ are linearly stable exactly for $1 < r < r_H$ and linearly unstable for $r > r_H$, where

$$
r_H = \frac{\sigma(\sigma + b + 3)}{\sigma - b - 1} .
$$

At $r = r_H$ the linearization at $C_\pm$ has a purely imaginary pair, so linear stability is inconclusive there, and the pair crosses the imaginary axis with real speed $\operatorname{Re}\,d\lambda/dr = b(\sigma - b - 1)/\bigl(2(a_1^2 + a_2)\bigr) > 0$, where $a_1 = \sigma + b + 1$ and $a_2 = b(\sigma + r_H)$: a transverse crossing of a simple imaginary pair, with the third eigenvalue $-a_1 < 0$.

**5. Classical Hopf bifurcation.** For the classical values $\sigma = 10$, $b = 8/3$ one has $r_H = 470/19$, and the nonlinear analysis reported by Sparrow (a nonzero first Lyapunov coefficient) shows that the transverse crossing is a nondegenerate subcritical Hopf bifurcation.

Proof sketch: along solutions, $\dot{V} = -2\bigl[x^2 - (1 + r)xy + y^2\bigr] - 2bz^2$, and the quadratic form in $(x, y)$ is positive definite iff $(1 + r)^2 < 4$, that is $r < 1$; at $r = 1$, $\dot{V} = -2(x - y)^2 - 2bz^2 \le 0$, and LaSalle's principle applies because the only invariant subset of $\{x = y, z = 0\}$ is the origin. The linearization at the origin has eigenvalue $-b$ and the eigenvalues of $\begin{pmatrix} -\sigma & \sigma \\ r & -1 \end{pmatrix}$, exactly one of which is positive iff $r > 1$. The reduced equation is odd by the symmetry, and its nonzero coefficients of $(r - 1)x$ and $x^3$ meet the hypotheses of the [pitchfork normal form](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/pitchfork-bifurcation-normal-form.md) with the supercritical orientation. At $C_\pm$ the characteristic polynomial is $\lambda^3 + a_1\lambda^2 + b(\sigma + r)\lambda + 2\sigma b(r - 1)$, and the Routh–Hurwitz condition reduces to $\sigma(\sigma + b + 3) + r(b + 1 - \sigma) > 0$, which gives item 4 and holds near $r = 1$. Implicit differentiation of the polynomial at $\lambda = i\sqrt{a_2}$ gives the crossing speed. Item 5 needs the first Lyapunov coefficient, which this linear analysis does not supply; it is taken from the nonlinear analysis in Sparrow.

Interpretation: the local analysis says nothing global about the attractor beyond $r_H$. For Lorenz's own parameters $\sigma = 10$, $b = 8/3$, $r = 28 > r_H$, Lorenz gave numerical evidence of nonperiodic flow, and Tucker proved by a computer-assisted argument that the system has a robust chaotic attractor, which attracts the trajectories in its basin; sensitive dependence on initial conditions there limits [weather predictability](lyapunov-error-growth-and-weather-predictability-horizon.md). At other parameters above $r_H$ the attractor need not be chaotic: Ovsyannikov and co-authors prove that stable periodic attractors occur at sufficiently high Rayleigh number.

## Depends on

- [Pitchfork bifurcation normal form](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/pitchfork-bifurcation-normal-form.md)

## Proof depends on

- [Pitchfork bifurcation normal form](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/pitchfork-bifurcation-normal-form.md)

## Sources

- E. N. Lorenz, Deterministic Nonperiodic Flow, J. Atmos. Sci. 20 (1963), 130–141, [DOI:10.1175/1520-0469(1963)020<0130:DNF>2.0.CO;2](https://doi.org/10.1175/1520-0469%281963%29020%3C0130:DNF%3E2.0.CO;2)
- C. Sparrow, The Lorenz Equations: Bifurcations, Chaos, and Strange Attractors, Springer (1982), Chapter 2, [DOI:10.1007/978-1-4612-5767-7](https://doi.org/10.1007/978-1-4612-5767-7)
- W. Tucker, A Rigorous ODE Solver and Smale's 14th Problem, Found. Comput. Math. 2 (2002), 53–117, [DOI:10.1007/s002080010018](https://doi.org/10.1007/s002080010018)
- I. Ovsyannikov, J. D. M. Rademacher, R. Welter, and B.-Y. Lu, Time Averages and Periodic Attractors at High Rayleigh Number for Lorenz-like Models, J. Nonlinear Sci. 33 (2023), Section 1, [DOI:10.1007/s00332-023-09933-x](https://doi.org/10.1007/s00332-023-09933-x)
