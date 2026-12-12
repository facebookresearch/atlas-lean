# Delarue-Inglis-Rubenthaler-Tanre global solvability of McKean-Vlasov integrate-and-fire networks

For the McKean-Vlasov model of an excitatory integrate-and-fire network with initial mass vanishing linearly at threshold, weak interaction gives a unique global solution whose firing rate is continuous and locally bounded.

Let $X_t = X_0 + \int_0^t b(X_s) ds + \alpha\, e(t) + W_t - M_t$ with reset at threshold $1$ (each hitting of $1$ resets $X$ to $0$ and increments the counting process $M$), where $e(t) = \mathbb{E}[M_t]$, $W$ is a Brownian motion, $b$ is Lipschitz, $\alpha \ge 0$, and $X_0 < 1$ has a bounded density $p_0$ with $p_0(x) \le C(1 - x)$ near $1$.

**Theorem (Delarue, Inglis, Rubenthaler and Tanre, 2015).** Under the hypotheses above, there is $\alpha_0 > 0$ depending on $b$, $C$ and $\|p_0\|_\infty$ such that for $\alpha < \alpha_0$ there exists a unique solution on $[0, \infty)$ with $e$ continuously differentiable,

$$
e \in C^1\big([0, \infty)\big), \qquad \sup_{t \in [0, T]} e'(t) < \infty \quad \text{for every } T > 0 ,
$$

so for weak interaction the mean-field network never blows up. For strong interaction solutions can blow up in finite time, with the firing rate $e'(t)$ becoming unbounded, under a separate sufficient condition on the initial law and the coupling given by the source; that condition and the strong-interaction statement are not part of this page. Physical solutions continuing past blow-up are a separate notion.

## Depends on

None.

## Proof depends on

- [McKean–Vlasov equation for multi-population neural networks](../../part-01/part-03/mean-field-limits-of-conductance-based-networks/mckean-vlasov-equation-for-multi-population-neural-networks.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Probabilistic McKean-Vlasov formulation with reset and the firing-rate functional.
2. Fixed-point argument and global solvability for small interaction alpha.
3. Finite-time blow-up for large alpha.

## Sources

- [F. Delarue, J. Inglis, S. Rubenthaler and E. Tanre, *Global solvability of a networked integrate-and-fire model of McKean-Vlasov type*, Ann. Appl. Probab. 25 (2015), 2096-2133](https://doi.org/10.1214/14-AAP1044)
