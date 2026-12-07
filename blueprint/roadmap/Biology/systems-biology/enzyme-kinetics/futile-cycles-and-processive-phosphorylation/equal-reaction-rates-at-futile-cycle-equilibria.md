# Equal reaction rates at futile-cycle equilibria

This page concerns the stoichiometry of the mass-action futile cycle, a cycle of enzyme-catalysed reaction chains that includes processive multisite phosphorylation. It asks which vectors of net reaction rates leave every concentration unchanged, and so how the reaction rates are related at an equilibrium.

**Network.** For $n \ge 1$ and $m_1, \dots, m_n \ge 1$, consider the mass-action futile cycle

$$P_{i-1} + E_i \rightleftharpoons C_{i1} \rightleftharpoons C_{i2} \rightleftharpoons \cdots \rightleftharpoons C_{i m_i} \longrightarrow P_i + E_i, \qquad i = 1, \dots, n,$$

with $P_n \equiv P_0$, forward rate constants $k_{ij} > 0$ ($j = 1, \dots, m_i + 1$) and reverse constants $k_{-ij} > 0$ ($j = 1, \dots, m_i$). Here the $P_i$ are the substrates, $E_i$ is the enzyme of chain $i$ and the $C_{ij}$ are its intermediate complexes. It includes processive multisite phosphorylation ($n = 2$, $m_1 = m_2 = m$).

The concentrations $x$ of all species obey $\dot x = S\, r(x)$, where $S$ is the stoichiometric matrix, whose column for each reaction gives the net change in each species that the reaction causes. Here $r$ is the vector of net reaction rates $r_{ij}$ in the forward direction, and $r_{ij}$ is the rate of the $j$-th reaction of chain $i$ ($j = 1, \dots, m_i + 1$). The kernel $\ker S$ is the set of vectors $v$ with $S v = 0$. The vector $\mathbf 1$ has one entry per reaction, and every entry equals 1. $\mathrm{span}(\mathbf 1)$ is the set of its real multiples. An equilibrium is a concentration vector $x$ with $S\, r(x) = 0$.

**Lemma.** $\ker S = \mathrm{span}(\mathbf 1)$; hence at any equilibrium all net reaction rates $r_{ij}$ are equal.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because the reaction graph is a single cycle of complexes, the only flux vectors balancing every species are the constant ones.

## Sources

- S. Rao, "Global stability of a class of futile cycles", Journal of Mathematical Biology 74(3) (2017) 709, Lemma 1, <https://doi.org/10.1007/s00285-016-1039-8>, PMCID PMC5258802.
