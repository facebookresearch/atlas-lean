# Finite potential bounds force independent signals

In the [optimal auction problem](the-optimal-multi-good-auction-problem-with-unknown-information.md), if $\sigma \in \mathcal I_k$ gives the inner maximum of (19) a finite value, then the marginal of $\sigma$ on $X(k)$ is $\rho$: signals are independent, and agent $i$'s signal has distribution $\rho_i$.

## Proof sketch

The coefficient of $\tilde t_i$ in (19) is

$$
\xi_i(x) = \sum_\theta \big(\sigma(x, \theta) + \tilde\nabla_i^+ \sigma(x, \theta)\big),
$$

and a non-zero coefficient lets $\tilde t_i$ drive the maximum to infinity. Solving the difference equation $\xi_i = 0$ in $x_i$ gives a marginal proportional to $\rho_i(x_i)$ in each coordinate, and iterating over $i$ with $\sum_{x_i} \rho_i(x_i) = 1$ gives the product $\rho$.

## Depends on

- [The optimal multi-good auction problem with unknown information](the-optimal-multi-good-auction-problem-with-unknown-information.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 5.1, Proposition 1 and its derivation (pp. 1417–1418).
