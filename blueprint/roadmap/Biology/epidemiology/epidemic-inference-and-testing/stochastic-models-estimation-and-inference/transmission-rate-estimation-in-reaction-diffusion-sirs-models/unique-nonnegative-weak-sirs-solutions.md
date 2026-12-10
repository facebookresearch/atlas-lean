# Unique nonnegative weak SIRS solutions

This page is about the weak solutions of the reaction–diffusion SIRS model with an infection rate between given bounds. It asks what holds for these solutions when the initial densities of the three host classes are nonnegative: whether the weak solution is the only one, and whether its densities stay nonnegative.

**Model.** Let $\Omega \subset \mathbb{R}^2$ be a bounded Lipschitz domain, $Q = (0,T)\times\Omega$, and let $y_1, y_2, y_3$ be the densities of susceptible, infected and recovered hosts with total density $y = y_1 + y_2 + y_3$. With positive diffusion coefficients $d_i$, birth/death rate $\mu$, recovery rate $\gamma$, loss-of-immunity rate $\kappa$ and a time-dependent infection rate $\beta(t)$,

$$\partial_t y_1 - d_1\Delta y_1 = \mu(y - y_1) - \beta\frac{y_1 y_2}{y} + \kappa y_3, \qquad \partial_t y_2 - d_2\Delta y_2 = \beta\frac{y_1 y_2}{y} - (\gamma + \mu) y_2, \qquad \partial_t y_3 - d_3\Delta y_3 = \gamma y_2 - (\kappa + \mu) y_3,$$

with homogeneous Neumann (no-flux) boundary conditions and initial data $y_{i,0} \in L^2(\Omega)$, $i = 1,2,3$. Set $y_1y_2/y := 0$ when $y_1 = 0$ or $y_2 = 0$. Write $f_1, f_2, f_3$ for the reaction terms, that is, the right-hand sides above.

**Weak solution.** With $V = H^1(\Omega)$ and $W(0,T) = \{v \in L^2(0,T;V) : \partial_t v \in L^2(0,T;V^*)\}$, a **weak solution** is a triple with $y_i \in W(0,T)$ such that $\int_\Omega \partial_t y_i\,\varphi + d_i\int_\Omega \nabla y_i\cdot\nabla\varphi = \int_\Omega f_i\,\varphi$ for a.e. $t \in (0,T)$ and every $\varphi \in V$, and $y_i(0) = y_{i,0}$.

**Admissible rates.** A rate $\beta$ is admissible when $\beta \in L^\infty(0,T)$ and $\beta_{\min} \le \beta \le \beta_{\max}$ a.e., where the bounds $\beta_{\min}, \beta_{\max} \in L^\infty(0,T)$ satisfy $0 \le \beta_{\min} \le \beta_{\max}$ a.e.

**Theorem.** Let $\beta$ be admissible. If moreover the $y_{i,0}$ are nonnegative, the weak solution is unique and nonnegative.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Existence of bounded weak SIRS solutions](existence-of-bounded-weak-sirs-solutions.md)

## Proof depends on

- [Existence of bounded weak SIRS solutions](existence-of-bounded-weak-sirs-solutions.md)

## Expansion

Testing with negative parts gives positivity and Gronwall gives uniqueness.

## Sources

- Karunia Putra Wijaya, "Estimation of time-space-varying parameters in dengue epidemic models", Communication in Biomathematical Sciences 1 (2017), 13, <https://doi.org/10.5614/cbms.2017.1.1.2>. Published version of arXiv:1711.04341, cited next; locators there refer to the arXiv version.
- Karunia Putra Wijaya, Thomas Goetz, "Estimation of time-space-varying parameters in dengue epidemic models", arXiv (2017). Theorem 3.2. <https://doi.org/10.48550/arXiv.1711.04341>
