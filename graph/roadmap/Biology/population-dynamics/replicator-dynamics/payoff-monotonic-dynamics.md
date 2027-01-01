# Payoff-monotonic dynamics of a matrix game

Let $n \ge 1$, let $A$ be a real $n \times n$ payoff matrix, let $\Delta = \{x \in \mathbb R^n : x_i \ge 0 \text{ for every } i,\ \sum_i x_i = 1\}$ be the strategy simplex, and let $H = \{x \in \mathbb R^n : \sum_i x_i = 1\}$. A *growth-rate function* is a continuously differentiable function $g = (g_1, \dots, g_n) \colon U \to \mathbb R^n$ on a set $U \subseteq H$ that is open in $H$ and contains $\Delta$, with

$$
\sum_{i=1}^n x_i\, g_i(x) = 0 \qquad (x \in U).
$$

The differential equation

$$
\dot x_i = x_i\, g_i(x) \qquad (i = 1, \dots, n)
$$

is a *payoff-monotonic dynamics* for $A$ if for every $x \in \Delta$ and all $i, j$

$$
g_i(x) > g_j(x) \iff (Ax)_i > (Ax)_j ,
$$

that is, at every state of the population a strategy has a larger growth rate than another exactly when it has a larger payoff. Consequently $g_i(x) = g_j(x)$ exactly when $(Ax)_i = (Ax)_j$. Strategies that are absent at $x$ are included in the condition. Asking $\sum_ix_ig_i(x)=0$ on all of $U$ rather than on $\Delta$ only is no restriction: replacing each $g_i$ by $g_i-\sum_jx_jg_j$ keeps the values on $\Delta$, keeps the smoothness, and makes the sum vanish on $U$.

The [replicator field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md) of $A$ is the case $g_i(x) = (Ax)_i - x \cdot Ax$.

## Depends on

- [Replicator Field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Expansion

A good expansion first finds the definition in Section 3 of Hofbauer and Sigmund's survey and compares it with the one above, in particular which smoothness is asked of the growth rates.

## Sources

- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>.
