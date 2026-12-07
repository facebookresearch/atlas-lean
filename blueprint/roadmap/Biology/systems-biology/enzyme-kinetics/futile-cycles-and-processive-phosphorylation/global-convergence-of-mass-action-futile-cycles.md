# Global convergence of mass-action futile cycles

This page concerns the long-time behaviour of the mass-action futile cycle, a cycle of enzyme-catalysed reaction chains that includes processive multisite phosphorylation. It asks where the trajectories of its mass-action equations go when they start in a given positive stoichiometric compatibility class.

**Network.** For $n \ge 1$ and $m_1, \dots, m_n \ge 1$, consider the mass-action futile cycle

$$P_{i-1} + E_i \rightleftharpoons C_{i1} \rightleftharpoons C_{i2} \rightleftharpoons \cdots \rightleftharpoons C_{i m_i} \longrightarrow P_i + E_i, \qquad i = 1, \dots, n,$$

with $P_n \equiv P_0$, forward rate constants $k_{ij} > 0$ ($j = 1, \dots, m_i + 1$) and reverse constants $k_{-ij} > 0$ ($j = 1, \dots, m_i$). Here the $P_i$ are the substrates, $E_i$ is the enzyme of chain $i$ and the $C_{ij}$ are its intermediate complexes. It includes processive multisite phosphorylation ($n = 2$, $m_1 = m_2 = m$).

The concentrations $x$ of all species obey $\dot x = S\, r(x)$, where $S$ is the stoichiometric matrix, whose column for each reaction gives the net change in each species that the reaction causes. Here $r$ is the vector of net reaction rates $r_{ij}$ in the forward direction, and $r_{ij}$ is the rate of the $j$-th reaction of chain $i$. Under mass action, with $[\,\cdot\,]$ a concentration, $r_{i1} = k_{i1}[P_{i-1}][E_i] - k_{-i1}[C_{i1}]$, $r_{ij} = k_{ij}[C_{i,j-1}] - k_{-ij}[C_{ij}]$ for $2 \le j \le m_i$, and $r_{i,m_i+1} = k_{i,m_i+1}[C_{i m_i}]$.

There are $n + 1$ conservation laws: total substrate $\sum_i [P_i] + \sum_{i,j} [C_{ij}] = \alpha$ and, for each chain, total enzyme $[E_i] + \sum_j [C_{ij}] = \beta_i$. A positive stoichiometric compatibility class is $\{x > 0 : x - x_0 \in \mathrm{im}(S)\}$. Here $x_0$ is an initial concentration vector, $x > 0$ means that every concentration is positive, and $\mathrm{im}(S)$ is the image of $S$. An equilibrium is a concentration vector $x$ with $S\, r(x) = 0$. By [Unique equilibrium of mass-action futile cycles](unique-equilibrium-of-mass-action-futile-cycles.md), each positive compatibility class contains exactly one equilibrium, which is the unique equilibrium of that class.

A trajectory is a solution $x(t)$, $t \ge 0$, of $\dot x = S\, r(x)$. It starts in a class when $x(0)$ lies in that class. It converges to a point $x^*$ when $x(t) \to x^*$ as $t \to \infty$.

**Theorem.** Every trajectory starting in a positive compatibility class converges to the unique equilibrium of that class.

## Depends on

- [Unique equilibrium of mass-action futile cycles](unique-equilibrium-of-mass-action-futile-cycles.md)

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)
- [Equal reaction rates at futile-cycle equilibria](equal-reaction-rates-at-futile-cycle-equilibria.md)
- [Unique equilibrium of mass-action futile cycles](unique-equilibrium-of-mass-action-futile-cycles.md)

## Expansion

For global stability, the piecewise linear in rates (PWLR) function

$$V(r) = \|r\|_\infty = \max_{i, j} |r_{ij}|$$

is nonincreasing along trajectories of the mass-action system $\dot x = S\, r(x)$. At a time when the maximum is attained by $|r_{ij}|$, its derivative is a nonnegative combination of differences $r_{kl} - r_{ij}$ of the opposite sign. LaSalle's invariance principle then shows that the largest invariant set in $\{\dot V = 0\}$ within a compatibility class is the equilibrium. This extends to longer chains the result previously obtained for processive phosphorylation with monotone systems theory.

## Sources

- S. Rao, "Global stability of a class of futile cycles", Journal of Mathematical Biology 74(3) (2017) 709, Theorem 7, <https://doi.org/10.1007/s00285-016-1039-8>, PMCID PMC5258802.
