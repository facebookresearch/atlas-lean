# Lucia-Muratov-Novaga theorem on linear versus nonlinear selection of the propagation speed

For fronts invading an unstable state, the minimal speed exceeds the linear speed $c_0 = 2\sqrt{f'(0)}$ if and only if, for some $c > c_0$, a nonzero admissible function has nonpositive exponentially weighted energy $\Phi_c$; the pushed front then minimizes $\Phi_{c^*}$ with zero energy.

Let $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$, $f'(0) > 0$, $f > 0$ on $(0, 1)$ and $f'(1) < 0$, let $F(u) = \int_0^u f$ and $c_0 = 2\sqrt{f'(0)}$, and let $c^*$ be the minimal front speed of $u_t = u_{xx} + f(u)$. For $c > 0$ let $H^1_c = \{v : e^{cx/2}v, e^{cx/2}v' \in L^2(\mathbb{R})\}$ and $\Phi_c[v] = \int_{\mathbb{R}} e^{cx}\left( \tfrac12 v'^2 - F(v) \right) dx$ for $v \in H^1_c$ with $0 \le v \le 1$.

**Theorem (Lucia–Muratov–Novaga 2004).** Under the hypotheses above

$$
c^* > c_0 \iff \text{there exist } c > c_0 \text{ and } v \in H^1_c \setminus \{0\}, \ 0 \le v \le 1, \text{ with } \Phi_c[v] \le 0 ,
$$

and if $c^* > c_0$ the front profile $U$ of speed $c^*$, suitably translated, minimizes $\Phi_{c^*}$ over the admissible functions with $\Phi_{c^*}[U] = 0$ (nonlinear selection, pushed front); otherwise $c^* = c_0$ (linear selection, pulled front). Every admissible critical point of $\Phi_c$ with values in $(0, 1)$ solves the Euler–Lagrange equation $v'' + cv' + f(v) = 0$; conversely, for $c > c_0$ a front of speed $c$ lies in $H^1_c$ if and only if $c = c^*$ and it is the minimal-speed front.

## Depends on

None.

## Proof depends on

- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Exponentially weighted energy and its admissible critical points
2. Existence of minimizers in weighted spaces and their energy at the critical speed
3. Characterization of nonlinear versus linear speed selection by nonpositive energy above the linear speed

## Sources

- [L. Lucia, C. B. Muratov and M. Novaga, *Linear vs. nonlinear selection for the propagation speed of the solutions of scalar reaction-diffusion equations invading an unstable equilibrium*, Comm. Pure Appl. Math. 57 (2004), 616-636](https://doi.org/10.1002/cpa.20014)
