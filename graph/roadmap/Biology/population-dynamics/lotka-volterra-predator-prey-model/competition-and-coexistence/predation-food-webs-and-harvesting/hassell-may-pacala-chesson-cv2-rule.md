# Hassell-May-Pacala-Chesson CV-squared greater than one rule for host-parasitoid persistence

For host–parasitoid models with a general escape function, the positive equilibrium is linearly stable when the elasticity of escape is positive and below the fraction parasitized, and unstable when it is above; in patchy environments this is summarized by the CV-squared-greater-than-one rule.

Let hosts $N_t$ and parasitoids $P_t$ follow $N_{t+1} = \lambda N_tf(P_t)$, $P_{t+1} = cN_t(1 - f(P_t))$ with $\lambda > 1$, $c > 0$, where $f$ is the fraction of hosts escaping parasitism, $C^1$ and strictly decreasing on $[0, \infty)$ with $f(0) = 1$ and $f(P) \to 0$ as $P \to \infty$. For $n$ patches of equal area with fixed fractions $\alpha_i > 0$ of hosts and $\beta_i > 0$ of parasitoids ($\sum_i\alpha_i = \sum_i\beta_i = 1$), parasitoid density $p_i = \beta_iP$ in patch $i$ and attack rate $a > 0$, the escape function is $f(P) = \sum_i\alpha_ie^{-a\beta_iP}$.

**Theorem (Hassell, May, Pacala and Chesson, 1991).** There is a unique positive equilibrium, with $f(P^*) = 1/\lambda$ and $N^* = \lambda P^*/(c(\lambda - 1))$. Its Jacobian has determinant $\lambda\kappa/(\lambda - 1)$ and trace $1 + \kappa/(\lambda - 1)$, where $\kappa = -P^*f'(P^*)/f(P^*) \ge 0$. Assume $f'(P^*) < 0$, so $\kappa > 0$. Then $1 + \det J - \operatorname{tr}J = \kappa > 0$ and $1 + \det J + \operatorname{tr}J > 0$, so by the Jury conditions the spectral radius of $J$ is less than one, and the equilibrium is locally asymptotically stable, when

$$
\kappa = -\frac{P^*f'(P^*)}{f(P^*)} < 1 - \frac{1}{\lambda},
$$

while for $\kappa > 1 - 1/\lambda$ the spectral radius exceeds one and the equilibrium is unstable. The cases $\kappa = 1 - 1/\lambda$ and $f'(P^*) = 0$ (where $J$ has the eigenvalue $1$) are not covered. For the patch model, where $f' < 0$ automatically, the source summarizes this exact condition by the approximate rule $\mathrm{CV}^2 > 1$, with $\mathrm{CV}^2$ the host-weighted squared coefficient of variation of the patch densities $p_i$ at equilibrium; for May's negative binomial escape function $f(P) = (1 + aP/k)^{-k}$, where $\mathrm{CV}^2 = 1/k$, the exact criterion is $k < 1$ for every $\lambda > 1$, in agreement with the rule.

## Depends on

None.

## Proof depends on

- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](../../../../../Analysis/numerical-analysis/stationary-iterative-methods/matrix-powers-tend-to-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The host–parasitoid map with a general escape function and its positive equilibrium.
2. The Jacobian at equilibrium and the Jury (discrete-time Routh–Hurwitz) conditions for a 2 × 2 map.
3. The exact elasticity criterion, its patch-model form and the CV^2 > 1 summary, exact for the negative binomial model.

## Sources

- [M. P. Hassell, R. M. May, S. W. Pacala and P. L. Chesson, *The persistence of host-parasitoid associations in patchy environments. I. A general criterion*, Amer. Nat. 138 (1991), 568-583](https://doi.org/10.1086/285235)
