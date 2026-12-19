# Convergence of gradient temporal-difference methods (GTD2 and TDC)

The gradient temporal-difference methods GTD2 and TDC minimize the mean-squared projected Bellman error with two-timescale updates and converge off-policy with linear features, where conventional TD can diverge.

**Theorem (convergence of GTD2 and TDC).** Let transitions $(\phi_k, r_k, \phi'_k)$ be i.i.d. with $\phi_k = \phi(s_k)$ drawn from a behavior distribution $d$ over states, $\phi'_k = \phi(s'_k)$ the features of a next state drawn from the target policy's transition kernel, bounded features and rewards, and discount $\gamma \in [0, 1)$. Let $A = \mathbb{E}[\phi_k (\phi_k - \gamma \phi'_k)^\top]$ and $b = \mathbb{E}[r_k \phi_k]$ with $A$ nonsingular and $C = \mathbb{E}[\phi_k \phi_k^\top]$ positive definite, so that the TD fixed point $\theta^* = A^{-1} b$ is the unique minimizer of the mean-squared projected Bellman error $\mathrm{MSPBE}(\theta) = \|V_\theta - \Pi T V_\theta\|_d^2$. With $\delta_k = r_k + \gamma \theta_k^\top \phi'_k - \theta_k^\top \phi_k$, the GTD2 updates are

$$
\theta_{k+1} = \theta_k + \alpha_k (\phi_k - \gamma \phi'_k)(\phi_k^\top w_k), \qquad w_{k+1} = w_k + \beta_k (\delta_k - \phi_k^\top w_k) \phi_k,
$$

and TDC replaces the first update by $\theta_{k+1} = \theta_k + \alpha_k \bigl( \delta_k \phi_k - \gamma \phi'_k (\phi_k^\top w_k) \bigr)$. If the step sizes satisfy $\sum \alpha_k = \sum \beta_k = \infty$, $\sum \alpha_k^2, \sum \beta_k^2 < \infty$ (for GTD2 with $\beta_k = \eta \alpha_k$ for a constant $\eta > 0$, for TDC with $\alpha_k / \beta_k \to 0$), then $\theta_k \to \theta^*$ with probability one for both algorithms, regardless of how $d$ relates to the target policy.

## Expansion

Both algorithms are stochastic gradient methods for $\mathrm{MSPBE}(\theta) = (b - A\theta)^\top C^{-1} (b - A\theta)$, with the auxiliary vector $w$ tracking $C^{-1}(b - A\theta)$; their mean dynamics are linear ODEs whose matrices are Hurwitz, so the ODE method for stochastic approximation (single-timescale for GTD2 with a joint matrix, two-timescale for TDC) gives convergence. Pages needed: the MSPBE and its quadratic form, the auxiliary-weight interpretation, the Hurwitz property of the mean dynamics, and the ODE method for single- and two-timescale stochastic approximation.

## Depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Proof depends on

- [Discounted TD(0) with sampled rewards and transitions converges](../sampled-discounted-td0-converges.md)

## Sources

- R. S. Sutton, H. R. Maei, D. Precup, S. Bhatnagar, D. Silver, C. Szepesvari and E. Wiewiora, *Fast gradient-descent methods for temporal-difference learning with linear function approximation*, Proceedings of the 26th International Conference on Machine Learning (ICML 2009), 993-1000, 2009, convergence theorems for GTD2 and TDC. <https://doi.org/10.1145/1553374.1553501>
