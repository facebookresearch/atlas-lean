# Modica–Mortola sharp-interface Gamma-convergence

As the interfacial width $\varepsilon \to 0^+$, the rescaled Ginzburg–Landau energies $\mathcal{F}_\varepsilon$ $\Gamma$-converge in $L^1(\Omega)$ to $c_0 \operatorname{Per}_\Omega(\{u = 1\})$ on $BV(\Omega; \{-1, 1\})$, with $c_0 = \frac{2\sqrt{2}}{3}$ for $F(u) = \frac{1}{4}(u^2 - 1)^2$.

Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with Lipschitz boundary, and let $F : \mathbb{R} \to [0, \infty)$ be continuous with $F(s) = 0$ if and only if $s \in \{-1, 1\}$ and at least linear growth $F(s) \ge c_1 |s| - c_2$ ($c_1 > 0$) as $|s| \to \infty$. For each $\varepsilon > 0$, define $\mathcal{F}_\varepsilon : L^1(\Omega) \to [0, +\infty]$ by

$$
\mathcal{F}_\varepsilon(u) = \begin{cases} \displaystyle \int_\Omega \left( \frac{\varepsilon}{2} |\nabla u(x)|^2 + \frac{1}{\varepsilon} F(u(x)) \right) dx & \text{if } u \in H^1(\Omega), \\[8pt] +\infty & \text{otherwise}. \end{cases}
$$

Define the surface-tension constant

$$
c_0 = \int_{-1}^{1} \sqrt{2 F(s)}\,ds > 0,
$$

which for the standard quartic potential $F(s) = \frac{1}{4}(s^2 - 1)^2$ equals

$$
c_0 = \int_{-1}^{1} \frac{1 - s^2}{\sqrt{2}}\,ds = \frac{2\sqrt{2}}{3}.
$$

**(1) Equicoercivity in $L^1(\Omega)$.** Along every sequence $\varepsilon_n \to 0^+$, any sequence $\{u_n\} \subset L^1(\Omega)$ with $\sup_n \mathcal{F}_{\varepsilon_n}(u_n) < \infty$ is precompact in $L^1(\Omega)$, and every $L^1$ cluster point $u$ belongs to $BV(\Omega; \{-1, 1\})$.

**(2) $\Gamma$-convergence to the perimeter functional.** As $\varepsilon \to 0^+$, $\mathcal{F}_\varepsilon \xrightarrow{\Gamma} \mathcal{F}_0$ in $L^1(\Omega)$, where

$$
\mathcal{F}_0(u) = \begin{cases} c_0 \operatorname{Per}_\Omega\bigl(\{x \in \Omega : u(x) = 1\}\bigr) & \text{if } u \in BV(\Omega; \{-1, 1\}), \\[4pt] +\infty & \text{otherwise}. \end{cases}
$$

The same $\Gamma$-limit holds under a prescribed mass constraint $\int_\Omega u\,dx = m \in (-|\Omega|, |\Omega|)$, yielding isoperimetric minimal-perimeter partitions in the sharp-interface limit.

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Gamma-convergence and fundamental minimizer theorem](gamma-convergence-and-fundamental-minimizer-theorem.md)

## Proof depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Gamma-convergence and fundamental minimizer theorem](gamma-convergence-and-fundamental-minimizer-theorem.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Definition of $BV(\Omega)$ and Caccioppoli perimeter $\operatorname{Per}_\Omega(E)$, plus the coarea formula for $W^{1,1}$ functions.
2. Modica–Mortola transformation $\Phi(t) = \int_{-1}^t \sqrt{2 F(s)}\,ds$ and the AM–GM lower bound $\mathcal{F}_\varepsilon(u) \ge \int_\Omega |\nabla(\Phi \circ u)|\,dx$, yielding both $L^1$ compactness and the $\Gamma$-liminf inequality.
3. Optimal one-dimensional heteroclinic standing-wave profile $q'(r) = \sqrt{2 F(q(r))}$ ($q(r) = \tanh(r / \sqrt{2})$ for $F(s) = \frac{1}{4}(s^2 - 1)^2$) solving the equipartition ODE.
4. Construction of the recovery sequence $u_\varepsilon(x) = q(d_E(x) / \varepsilon)$ via smooth-boundary approximation of finite-perimeter sets and signed distance functions.

## Sources

- [L. Modica, *The gradient theory of phase transitions and the minimal interface criterion*, Arch. Ration. Mech. Anal. 98(2) (1987), 123–142](https://doi.org/10.1007/bf00251230), Proposition 1, Proposition 2, and Theorem 1.
- [A. Braides, *$\Gamma$-Convergence for Beginners*, Oxford University Press, 2002](https://doi.org/10.1093/acprof:oso/9780198507840.001.0001), Chapter 6, Theorem 6.4.
