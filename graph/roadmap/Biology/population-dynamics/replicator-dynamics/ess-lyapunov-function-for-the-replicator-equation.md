# Lyapunov characterization of evolutionarily stable states for the replicator equation

This node covers the following result. For the replicator equation $\dot x_i = x_i\bigl((Ax)_i - x^{\mathsf T} A x\bigr)$ on the simplex $S_n$, let $V(x) = \prod_i x_i^{p_i}$ for $p \in S_n$; $V$ attains its unique maximum on $S_n$ at $p$, and along solutions $\dot V = V\,(p^{\mathsf T} A x - x^{\mathsf T} A x)$. Then $p$ is an evolutionarily stable strategy if and only if $V$ is a strict local Lyapunov function at $p$, that is $V$ increases strictly along every solution through a point $x \neq p$ of $S_n$ near $p$. Hence every evolutionarily stable strategy is asymptotically stable, both when $p$ lies in the interior of $S_n$ (all $p_i > 0$) and when $p$ lies on its boundary.

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Lyapunov product for a simplex state](evolutionarily-stable-strategies/lyapunov-product-for-a-simplex-state.md)

## Proof depends on

- [Invariance of the simplex](mem-simplex.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Unique maximum of the Lyapunov product](evolutionarily-stable-strategies/unique-maximum-of-the-lyapunov-product.md)
- [Derivative of the Lyapunov product along replicator solutions](evolutionarily-stable-strategies/derivative-of-the-lyapunov-product.md)

## Expansion


The Lyapunov product, its unique maximum, and its derivative along replicator solutions isolate the function and the calculation used in D4. To complete the characterization, give the ESS payoff criterion in D1 and its equivalent local payoff inequality in D3, then use the derivative identity to compare D3 with positivity of the derivative throughout a punctured neighborhood of the reference state in the simplex. The stability conclusions are covered by [An interior evolutionarily stable state is asymptotically stable](../stability-of-evolutionarily-stable-states/asymptotically-stable.md) and [Every ESS is asymptotically stable](../stability-of-boundary-evolutionarily-stable-stra/is-asymptotically-stable-2.md).

## Sources

- J. Hofbauer, P. Schuster and K. Sigmund, A note on evolutionary stable strategies and game dynamics, J. Theor. Biol. 81 (1979), 609–612. <https://doi.org/10.1016/0022-5193(79)90058-4>
