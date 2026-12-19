# Continuity of odd reflection across the real axis

**Lemma (Lebl, §7.3.2, proof of Theorem 7.3.3, p. 186).** Let $U$ be a plane domain invariant under complex conjugation. Let $u$ be a continuous real-valued function on $U\cap\{z:\operatorname{Im}z\ge 0\}$ that vanishes on $U\cap\mathbb R$. Then the function $F$ defined on $U$ by

$$
F(z)=\begin{cases}
u(z), & \operatorname{Im}z\ge 0,\\
-u(\bar z), & \operatorname{Im}z<0
\end{cases}
$$

is continuous. Indeed, the two formulas give continuous functions on the respective closed halves of $U$ and agree on their intersection, where both are zero.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Real axis](../real-axis.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.3.2, proof of Theorem 7.3.3, p. 186.
