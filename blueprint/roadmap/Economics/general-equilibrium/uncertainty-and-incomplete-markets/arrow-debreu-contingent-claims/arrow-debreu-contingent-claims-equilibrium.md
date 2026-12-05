# Arrow–Debreu contingent-claims equilibrium

An Arrow–Debreu contingent-claims equilibrium specializes Walrasian equilibrium to contingent commodity space $\mathbb{R}_+^{L(1 + |S|)}$, pairing date-0 state-contingent prices with an allocation satisfying consumer optimality and exact clearing at every date-event node.

Let $(I, L, S, (X_i, U_i, \omega_i)_{i \in I})$ be a [date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md). A pair $(p^*, x^*)$ consisting of a nonzero contingent price vector $p^* = (p_0^*, (p_s^*)_{s \in S})$ in $\mathbb{R}_+^{L(1 + |S|)}$ and an allocation $x^* = (x_i^*)_{i \in I} \in \prod_{i \in I} X_i$ is an **Arrow–Debreu contingent-claims equilibrium** if $(p^*, x^*)$ is a [Walrasian equilibrium](../../first-welfare-theorem/is-walrasian-equilibrium.md) of the $L(1 + |S|)$-good pure exchange economy that clears every market exactly:

1. **Consumer optimality:** for every consumer $i \in I$, $x_i^*$ maximizes $U_i(x_i)$ over the single date-0 budget set

    $$
    B_i(p^*) = \left\{ x_i \in X_i : p_0^* \cdot x_{i,0} + \sum_{s \in S} p_s^* \cdot x_{i,s} \le p_0^* \cdot \omega_{i,0} + \sum_{s \in S} p_s^* \cdot \omega_{i,s} \right\}.
    $$

2. **Exact market clearing:** for every date-event node $n \in \{0\} \cup S$, $\sum_{i \in I} x_{i,n}^* = \sum_{i \in I} \omega_{i,n}$.

## Depends on

- [Date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md)
- [Walrasian equilibrium of an exchange economy](../../first-welfare-theorem/is-walrasian-equilibrium.md)

## Proof depends on

None.

## Sources

- Gerard Debreu, *Theory of Value: An Axiomatic Analysis of Economic Equilibrium*, Cowles Foundation Monograph 17, Yale University Press, 1959, [publisher](https://cowles.yale.edu/publications/monographs/theory-value), Chapter 7, Section 7.4 (p. 102).
- Kenneth J. Arrow and Gerard Debreu, "Existence of an Equilibrium for a Competitive Economy", *Econometrica* 22(3):265–290, 1954, [doi:10.2307/1907353](https://doi.org/10.2307/1907353), Sections 1–3 (pp. 266–274).
