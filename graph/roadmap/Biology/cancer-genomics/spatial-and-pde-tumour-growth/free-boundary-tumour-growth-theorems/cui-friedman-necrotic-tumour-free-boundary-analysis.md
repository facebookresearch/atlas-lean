# Cui-Friedman theorem on the free-boundary model of necrotic tumour growth

For the radially symmetric necrotic tumour model with outer and necrotic-core free boundaries, solutions are global and unique, and the stationary tumour is nonnecrotic, necrotic or absent according to explicit comparisons of nutrient thresholds and radii.

Let $0 < \hat\sigma < \tilde\sigma < \bar\sigma$ and $s, \nu > 0$. A radial tumour $\{\lvert x\rvert < R(t)\} \subset \mathbb{R}^3$ has a necrotic core $\{\lvert x\rvert < \rho(t)\}$, $0 \le \rho < R$; the quasi-steady nutrient solves $\Delta\sigma = \sigma$ in the viable shell, $\sigma = \bar\sigma$ at $\lvert x\rvert = R$, and $\sigma = \hat\sigma$, $\partial_r\sigma = 0$ at $\lvert x\rvert = \rho$ when $\rho > 0$; the core is empty ($\rho = 0$) exactly when the nutrient minimum is at least $\hat\sigma$. The outer radius obeys $R^2R' = s\int_\rho^R (\sigma - \tilde\sigma)r^2\,dr - \tfrac{\nu}{3}\rho^3$. Let $R_c$ solve $R_c/\sinh R_c = \hat\sigma/\bar\sigma$ (the radius at which the nonnecrotic profile $\sigma = \bar\sigma R\sinh r/(r\sinh R)$ reaches $\hat\sigma$ at the centre), and let $R_0$ solve $3(R_0\coth R_0 - 1)/R_0^2 = \tilde\sigma/\bar\sigma$.

**Theorem (Cui–Friedman 2001).** Under the hypotheses above the problem has a unique global solution for every $R(0) > 0$, and it has a unique stationary solution, which is

$$
\begin{cases} \text{nonnecrotic}, \ (R_s, \rho_s) = (R_0, 0), & \text{if } R_0 \le R_c, \\ \text{necrotic}, \ 0 < \rho_s < R_s, & \text{if } R_0 > R_c, \end{cases}
$$

with the nutrient touching $\hat\sigma$ at the centre with zero core radius when $R_0 = R_c$; solutions converge to the stationary solution as $t \to \infty$, as shown in the source. The nonnecrotic candidate is infeasible when $R_0 > R_c$ because its central nutrient falls below $\hat\sigma$, which forces a core. If instead $\bar\sigma \le \tilde\sigma$, the integrand is nonpositive and the tumour regresses.

## Depends on

None.

## Proof depends on

- [Greenspan's theorem on diffusion-limited growth and the steady state of a necrotic multicellular spheroid](greenspan-diffusion-limited-necrotic-tumour-steady-state.md)
- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-free-boundary radial model with a necrotic core and the nutrient thresholds
2. Existence and uniqueness by transformation to fixed domains and fixed-point arguments
3. Classification of the stationary tumour by comparing the nonnecrotic radius with the necrosis radius, and convergence

## Sources

- [S. Cui and A. Friedman, *Analysis of a Mathematical Model of the Growth of Necrotic Tumors*, J. Math. Anal. Appl. 255 (2001), 636-677](https://doi.org/10.1006/jmaa.2000.7306)
