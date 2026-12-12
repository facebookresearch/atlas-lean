# Josephson Hyperscaling Inequality

For the ferromagnetic Ising model approaching its critical point from high temperature, the specific-heat exponent $\alpha$ and correlation-length exponent $\nu$ satisfy the hyperscaling inequality $d\nu \ge 2 - \alpha$.

Let $d \ge 2$ and consider the nearest-neighbour ferromagnetic Ising model on $\mathbb{Z}^d$ with energy $-\sum_{\langle x y \rangle} \sigma_x \sigma_y$, zero field, inverse temperature $\beta > 0$ and critical inverse temperature $\beta_c \in (0, \infty)$. For $0 < \beta < \beta_c$ the Gibbs state is unique; let $\tau_\beta(x) = \langle \sigma_0 \sigma_x \rangle_\beta$, let $e_1$ be the first unit vector, and define the correlation length $\xi(\beta) \in (0, \infty)$ by

$$
\frac{1}{\xi(\beta)} = \lim_{n \to \infty} - \frac{1}{n} \log \tau_\beta(n e_1),
$$

the limit existing by subadditivity. Let $p(\beta)$ be the pressure (free energy per site times $-\beta$), which is twice continuously differentiable on $(0, \beta_c)$, and let $c(\beta) = \beta^2 p''(\beta)$ be the specific heat per site. If the limits

$$
\alpha = \lim_{\beta \uparrow \beta_c} \frac{\log c(\beta)}{\log (1/(\beta_c - \beta))}, \qquad \nu = \lim_{\beta \uparrow \beta_c} \frac{\log \xi(\beta)}{\log (1/(\beta_c - \beta))}
$$

exist in $\mathbb{R}$, then

$$
d \nu \ge 2 - \alpha .
$$

## Context

Hyperscaling relations tie thermodynamic singularities to the size of correlated regions; equality $d\nu = 2 - \alpha$ holds for the two- and three-dimensional Ising classes, while strict inequality above four dimensions signals mean-field behaviour. The inequality rigorously supports the picture that each correlation volume carries a free energy of order $k_B T$ at criticality.

## Depends on

None.

## Proof depends on

None.

## Expansion

Following Josephson's idea, one bounds the distance to criticality from below using quantities on the scale of the correlation length: if correlations in a block of side of order $\xi(\beta)$ are small enough, a finite-volume criterion of Simon-Lieb type shows that the system is still subcritical at a slightly larger inverse temperature $\beta'$. The change of the block quantity between $\beta$ and $\beta'$ is controlled by energy fluctuations in the block, which by the Cauchy-Schwarz inequality are bounded by $(\beta' - \beta)$ times the square root of the block volume times the specific heat. This yields an estimate of the form $(\beta_c - \beta)^2 \, c(\beta) \, \xi(\beta)^d \ge \mathrm{const} > 0$ near $\beta_c$, and taking logarithms gives $\alpha \ge 2 - d\nu$. Twice-differentiability of $p$ below $\beta_c$ uses summability of truncated energy-energy correlations, obtained from the Lebowitz inequality and exponential decay of $\tau_\beta$. Prerequisites are the GKS and Lebowitz correlation inequalities, the Simon-Lieb inequality, subadditivity of $-\log \tau_\beta(n e_1)$, and existence of the infinite-volume pressure and its derivatives.

## Sources

- [B. D. Josephson, Inequality for the specific heat: I. Derivation, Proc. Phys. Soc. 92 (1967) 269-275](https://doi.org/10.1088/0370-1328/92/2/301)
- [A. D. Sokal, Rigorous proof of the high-temperature Josephson inequality for critical exponents, J. Stat. Phys. 25 (1981) 51-56](https://doi.org/10.1007/BF01008478)
