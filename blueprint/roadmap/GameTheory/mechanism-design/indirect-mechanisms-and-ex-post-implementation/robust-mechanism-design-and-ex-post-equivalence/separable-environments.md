# Separable environments

A [payoff environment](payoff-environments-and-social-choice-correspondences.md) with social choice correspondence $F$ is *separable* if $Y = Y_0 \times Y_1 \times \dots \times Y_I$, each agent's utility depends only on the common component and his own private component, $u_i((y_0, y_1, \dots, y_I), \theta) = u_i(y_0, y_i, \theta)$, and there are a function $f_0 : \Theta \to Y_0$ and correspondences $F_i$ from $\Theta$ to the nonempty subsets of $Y_i$ with

$$
F(\theta) = \{f_0(\theta)\} \times F_1(\theta) \times \dots \times F_I(\theta).
$$

Every social choice function, taking each $Y_i$ to be a single point, and every quasilinear environment, taking $Y_i = \mathbb{R}$, $u_i(y_0, y_i, \theta) = v_i(y_0, \theta) + y_i$ and $F_i(\theta) = \mathbb{R}$, are separable. A separable environment is *compact* if each $u_i(y_0, y_i, \theta)$ is continuous in $y_i$ and each $F_i(\theta)$ is a compact subset of $Y_i$, for a topology on each $Y_i$.

## Depends on

- [Payoff environments and social choice correspondences](payoff-environments-and-social-choice-correspondences.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 4.1 (pp. 1793–1794) and Section 4.2 (p. 1796).
