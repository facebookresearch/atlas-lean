# Thomas's evolutionarily stable sets are asymptotically stable

Evolutionarily stable sets—closed sets of neutrally stable strategies closed under neutral drift—are asymptotically stable for the replicator dynamics, generalizing the stability of ESS.

Let $A$ be the payoff matrix of a symmetric $n$-strategy game and $\Delta$ the simplex of mixed strategies. A nonempty closed set $E \subseteq \Delta$ is an evolutionarily stable set if every $x \in E$ has a neighbourhood $U$ such that $x \cdot Ay \ge y \cdot Ay$ for all $y \in U$, with equality only if $y \in E$.

**Theorem (Thomas, 1985).** Every evolutionarily stable set $E$ consists of Nash equilibria, and it is asymptotically stable for the replicator dynamics $\dot x_i = x_i((Ax)_i - x \cdot Ax)$:

$$
\forall\, \text{nbhd } V \supseteq E\ \exists\, \text{nbhd } W \supseteq E : x(0) \in W \Rightarrow x(t) \in V\ \forall t \ge 0,\ \operatorname{dist}(x(t), E) \to 0.
$$

Singleton evolutionarily stable sets are exactly the evolutionarily stable strategies; connected components of neutrally stable equilibria in, e.g., games with continua of equilibria are covered.

## Depends on

None.

## Proof depends on

- [Lyapunov characterization of evolutionarily stable states](../../../../../Biology/population-dynamics/replicator-dynamics/ess-lyapunov-function-for-the-replicator-equation.md)
- [An evolutionarily stable state is a Nash equilibrium](../../../../../Biology/population-dynamics/stability-of-evolutionarily-stable-states/is-nash-2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Neutrally stable strategies and evolutionarily stable sets.
2. Local Lyapunov functions given by relative entropy with respect to points of E.
3. Asymptotic stability of evolutionarily stable sets and the singleton case.

## Sources

- [B. Thomas, *On evolutionarily stable sets*, J. Math. Biol. 22 (1985), 105-115](https://doi.org/10.1007/BF00276549)
