# Balanced aggregate excess growth

In the [optimal auction problem](the-optimal-multi-good-auction-problem-with-unknown-information.md), a function $\Lambda : X(k) \to \mathbb R$ equals

$$
\Lambda(x) = \sum_i \nabla_i^+ t_i(x) - \sum_i t_i(x) \ \text{ for all } x
$$

for some transfers $t : X(k) \to \mathbb R^N$ with $t_i(0, x_{-i}) = 0$ for all $i$ and $x_{-i}$ if and only if $\sum_x \rho(x) \Lambda(x) = 0$.

## Proof sketch

By Fredholm's alternative the linear system has a solution unless some $\tilde\rho$ with $\sum_x \tilde\rho(x)\Lambda(x) \ne 0$ annihilates its range. The annihilating condition is a recursion in each coordinate that determines $\tilde\rho$ from $\tilde\rho(0)$, giving $\tilde\rho = \tilde\rho(0)\,\rho / \rho(0)$, so a solution exists exactly when $\Lambda$ has zero mean under $\rho$.

## Depends on

- [The optimal multi-good auction problem with unknown information](the-optimal-multi-good-auction-problem-with-unknown-information.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "On the Structure of Informationally Robust Optimal Mechanisms", Econometrica 92(5) (2024), 1391–1438, doi:10.3982/ECTA20240, Section 5.1, Lemma 1 and its proof (pp. 1420–1421).
