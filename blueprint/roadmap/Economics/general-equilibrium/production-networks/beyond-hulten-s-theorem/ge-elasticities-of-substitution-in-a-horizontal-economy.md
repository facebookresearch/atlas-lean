# GE elasticities of substitution in a horizontal economy

Fix $\theta_0 > 0$ with $\theta_0 \ne 1$, $\omega_g \in [0, 1]$, and weights $\omega_{0i} > 0$ with $\sum_{i=1}^N \omega_{0i} = 1$. A *horizontal economy* has $N$ goods, $N$ specific labors and one general labor, with no intermediate inputs.

- Good $i$ is produced from its specific labor $l_{is}$ and general labor $l_{ig}$:

    $$\frac{y_i}{\bar y_i} = A_i \Bigl(\frac{l_{is}}{\bar l_{is}}\Bigr)^{1 - \omega_g}\Bigl(\frac{l_{ig}}{\bar l_{ig}}\Bigr)^{\omega_g}.$$

- Each specific labor is in fixed supply $\bar l_{is}$, and the general labor is in fixed supply $l_g = \sum_i \bar l_{ig}$, with steady-state allocation $\bar l_{ig} = \omega_{0i}\, l_g$.
- Consumption is $c_i = y_i$, and aggregate output is

    $$\frac{Y}{\bar Y} = \Bigl(\sum_i \omega_{0i}\Bigl(\frac{c_i}{\bar c_i}\Bigr)^{r}\Bigr)^{1/r}, \qquad r = \frac{\theta_0 - 1}{\theta_0}, \qquad \bar c_i = \bar y_i.$$

Let $Y(A)$ be the maximum of aggregate output over allocations of the general labor, the efficient output.

**Theorem.** Let

$$\kappa = \frac{\theta_0 - 1}{\theta_0(1 - \omega_g) + \omega_g}.$$

Then:

1. $Y(A)/\bar Y = \bigl(\sum_i \omega_{0i} A_i^{\kappa}\bigr)^{1/\kappa}$.
2. The first-order effects $s_i = \partial \log Y/\partial \log A_i$ are $\omega_{0i}$ at $A = (1, \dots, 1)$, and $\sum_i s_i = 1$ everywhere. So the input-output multiplier is $\xi = 1$, with $\partial \log \xi/\partial \log A_i = 0$.
3. All GE elasticities of substitution of $Y$ are equal, with $1 - 1/\rho_{ij} = \kappa$, that is, when $\kappa \ne 1$,

    $$\rho_{ij} = \rho = \frac{\theta_0(1 - \omega_g) + \omega_g}{\theta_0(1 - \omega_g) + \omega_g + (1 - \theta_0)}.$$

4. At $A = (1, \dots, 1)$,

    $$\dfrac{\partial^2 \log Y}{\partial (\log A_i)^2} = \omega_{0i}(1 - \omega_{0i})\Bigl(1 - \dfrac{1}{\rho}\Bigr).$$

**Proof.**

- *The efficient allocation.* Write $z_i = l_{ig}/\bar l_{ig}$; the general-labor constraint is $\sum_i \omega_{0i} z_i = 1$. Specific labors are at their supplies, so $Y/\bar Y = \Phi(z)^{1/r}$ with $\Phi(z) = \sum_i \omega_{0i} A_i^r z_i^{\beta}$ and $\beta = \omega_g r < 1$.
    - If $\omega_g = 0$, then $\Phi$ does not depend on $z$ and $\kappa = r$, which gives part 1.
    - Otherwise, $\beta \ne 0$. If $r > 0$, then $0 < \beta < 1$, and maximizing $Y$ means maximizing the strictly concave $\Phi$. If $r < 0$, then $\beta < 0$, and it means minimizing the strictly convex $\Phi$.

    In both cases the first-order condition on the constraint set, $A_i^r z_i^{\beta - 1} = \mu$ for a common $\mu$, characterizes the unique optimum. It gives $z_i = A_i^{\kappa}/S$ with $S = \sum_k \omega_{0k} A_k^{\kappa}$, since $r/(1 - \beta) = \kappa$. Then

    $$A_i^r z_i^{\beta} = A_i^{r + \beta\kappa} S^{-\beta} = A_i^{\kappa} S^{-\beta},$$

    because $r + \beta\kappa = \kappa$. So $\Phi = S^{1 - \beta}$, and $Y/\bar Y = S^{(1-\beta)/r} = S^{1/\kappa}$.

- *Parts 2 and 4.* Part 1 has the form of the [log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md) with $c_i = \omega_{0i}$ and $\eta = \kappa \ne 0$. That page gives $s_i = \omega_{0i} A_i^\kappa / S$, so $\sum_i s_i = 1$, and the second derivative $\kappa\, \omega_{0i}(1 - \omega_{0i})$ at $A = (1, \dots, 1)$.
- *Part 3.* With $Y_i = \partial Y/\partial A_i = Y s_i/A_i$,

    $$\log\frac{Y_i}{Y_j} = (\kappa - 1)(\log A_i - \log A_j) + \log\frac{\omega_{0i}}{\omega_{0j}},$$

    so $1/\rho_{ij} = -\partial \log(Y_i/Y_j)/\partial \log A_i = 1 - \kappa$. Solving for $\rho$ gives the stated expression. ∎

The [GE elasticities of substitution](ge-elasticities-of-substitution-and-the-input-output-multiplier.md) are those of the efficient output function $Y$. By [Hulten's theorem](hulten-s-theorem.md), the $s_i$ are the equilibrium sales shares.

## Depends on

- [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md)

## Proof depends on

- [Log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 3.1, the horizontal economy, equation (6) and Proposition 5. Locators are to NBER Working Paper 23145, revised September 2018, pp. 16–18.
