# Type spaces with known payoff types

In a [payoff environment](payoff-environments-and-social-choice-correspondences.md), a *type space* $\mathcal T = (T_i, \hat\theta_i, \hat\pi_i)_{i=1}^I$ consists of, for each agent $i$, a measurable space $T_i$ of types, a measurable map $\hat\theta_i : T_i \to \Theta_i$ giving each type's payoff type, and a map $\hat\pi_i : T_i \to \Delta(T_{-i})$ giving each type's belief, a probability measure on $T_{-i} = \prod_{j \neq i} T_j$; write $T = \prod_i T_i$ and $\hat\theta(t) = (\hat\theta_1(t_1), \dots, \hat\theta_I(t_I))$.

The type space is a *payoff type space* if each $T_i = \Theta_i$ and each $\hat\theta_i$ is the identity. It is *finite* if each $T_i$ is finite, and a finite type space has *full support* if $\hat\pi_i(t_i)[t_{-i}] > 0$ for all $i$ and $t$. A finite type space satisfies the *common prior assumption* with prior $p \in \Delta(T)$ if $\sum_{t_{-i}} p(t_i, t_{-i}) > 0$ for all $i$ and $t_i$, and

$$
\hat\pi_i(t_i)[t_{-i}] = \frac{p(t_i, t_{-i})}{\sum_{t'_{-i} \in T_{-i}} p(t_i, t'_{-i})}.
$$

## Depends on

- [Payoff environments and social choice correspondences](payoff-environments-and-social-choice-correspondences.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Sections 2.2 and 2.4 (pp. 1776 and 1779).
