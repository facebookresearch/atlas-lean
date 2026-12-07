# Existence of an optimal SIRS transmission rate

This page is about estimating a time-dependent transmission rate in the reaction–diffusion SIRS model from observed infected densities. The rate is chosen between given bounds to minimize a least-squares misfit plus a quadratic penalty. The page asks whether this estimation problem has a global minimizer.

**Model.** Let $\Omega \subset \mathbb{R}^2$ be a bounded Lipschitz domain, $Q = (0,T)\times\Omega$, and let $y_1, y_2, y_3$ be the densities of susceptible, infected and recovered hosts with total density $y = y_1 + y_2 + y_3$. With positive diffusion coefficients $d_i$, birth/death rate $\mu$, recovery rate $\gamma$, loss-of-immunity rate $\kappa$ and a time-dependent infection rate $\beta(t)$,

$$\partial_t y_1 - d_1\Delta y_1 = \mu(y - y_1) - \beta\frac{y_1 y_2}{y} + \kappa y_3, \qquad \partial_t y_2 - d_2\Delta y_2 = \beta\frac{y_1 y_2}{y} - (\gamma + \mu) y_2, \qquad \partial_t y_3 - d_3\Delta y_3 = \gamma y_2 - (\kappa + \mu) y_3,$$

with homogeneous Neumann (no-flux) boundary conditions and initial data $y_{i,0} \in L^2(\Omega)$, $i = 1,2,3$. Set $y_1y_2/y := 0$ when $y_1 = 0$ or $y_2 = 0$. Write $f_1, f_2, f_3$ for the reaction terms, that is, the right-hand sides above. With $V = H^1(\Omega)$ and $W(0,T) = \{v \in L^2(0,T;V) : \partial_t v \in L^2(0,T;V^*)\}$, a **weak solution** is a triple with $y_i \in W(0,T)$ such that $\int_\Omega \partial_t y_i\,\varphi + d_i\int_\Omega \nabla y_i\cdot\nabla\varphi = \int_\Omega f_i\,\varphi$ for a.e. $t \in (0,T)$ and every $\varphi \in V$, and $y_i(0) = y_{i,0}$.

**Estimation problem.** Given observed infected densities $y_2^d$ and $\omega > 0$, minimize

$$J(y,\beta) = \frac12\int_Q (y_2 - y_2^d)^2\, dx\, dt + \frac{\omega}{2}\int_Q \beta^2\, dx\, dt$$

over $\beta \in L^\infty(0,T)$ with $\beta_{\min} \le \beta \le \beta_{\max}$ a.e., where the bounds $\beta_{\min}, \beta_{\max} \in L^\infty(0,T)$ satisfy $0 \le \beta_{\min} \le \beta_{\max}$ a.e. (the ordering makes the admissible set nonempty, and the $L^\infty$ bounds make it bounded), subject to the model, with $y$ its weak solution for $\beta$.

**Theorem.** The estimation problem has at least one globally optimal minimizer $\beta \in L^\infty(0,T)$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Existence of bounded weak SIRS solutions](existence-of-bounded-weak-sirs-solutions.md)
- [Unique nonnegative weak SIRS solutions](unique-nonnegative-weak-sirs-solutions.md)

## Expansion

A minimizing sequence is bounded in $L^\infty$ and has a weak-$*$ convergent subsequence; the states are bounded in $W(0,T)$ and converge strongly in $L^2(Q)$ by Aubin–Lions, which suffices to pass to the limit in the term linear in $\beta$, and $J$ is weakly lower semicontinuous.

## Sources

- Karunia Putra Wijaya, "Estimation of time-space-varying parameters in dengue epidemic models", Communication in Biomathematical Sciences 1 (2017), 13, <https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next; locators there refer to the arXiv version.
- Karunia Putra Wijaya, Thomas Goetz, "Estimation of time-space-varying parameters in dengue epidemic models", arXiv (2017). Theorem 4.1. <https://doi.org/10.48550/arXiv.1711.04341>
