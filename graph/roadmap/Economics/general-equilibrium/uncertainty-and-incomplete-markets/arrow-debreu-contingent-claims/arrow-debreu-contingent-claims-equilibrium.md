# Arrow–Debreu contingent-claims equilibrium

An Arrow–Debreu contingent-claims equilibrium specializes Walrasian equilibrium to contingent commodity space $\mathbb{R}_+^{L |\mathcal{N}|}$, pairing date-0 state-contingent prices with an allocation satisfying consumer optimality and exact clearing at every date-event node.

Let $(I, L, S, (X_i, U_i, \omega_i)_{i \in I})$ be a [date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md) with node set $\mathcal{N}$. A pair $(p^*, x^*)$ consisting of a nonzero contingent price vector $p^* = (p_n^*)_{n \in \mathcal{N}}$ in $\mathbb{R}_+^{L |\mathcal{N}|}$ and an allocation $x^* = (x_i^*)_{i \in I} \in \prod_{i \in I} X_i$ is an **Arrow–Debreu contingent-claims equilibrium** if $(p^*, x^*)$ is a [Walrasian equilibrium](../../first-welfare-theorem/is-walrasian-equilibrium.md) of the $L |\mathcal{N}|$-good pure exchange economy that clears every market exactly:

1. **Consumer optimality:** for every consumer $i \in I$, $x_i^*$ maximizes $U_i(x_i)$ over the single date-0 budget set

    $$
    B_i(p^*) = \left\{ x_i \in X_i : \sum_{n \in \mathcal{N}} p_n^* \cdot x_{i,n} \le \sum_{n \in \mathcal{N}} p_n^* \cdot \omega_{i,n} \right\}.
    $$

2. **Exact market clearing:** for every date-event node $n \in \mathcal{N}$, $\sum_{i \in I} x_{i,n}^* = \sum_{i \in I} \omega_{i,n}$.

## Depends on

- [Date-event contingent-commodity exchange economy](date-event-tree-and-contingent-commodities.md)
- [Walrasian equilibrium of an exchange economy](../../first-welfare-theorem/is-walrasian-equilibrium.md)

## Proof depends on

None.

## Sources

- Gerard Debreu, *Theory of Value: An Axiomatic Analysis of Economic Equilibrium*, Cowles Foundation Monograph 17, Yale University Press, 1959, [publisher](https://cowles.yale.edu/publications/monographs/theory-value), Chapter 7, Section 7.6 (pp. 101–102).
- Kenneth J. Arrow and Gerard Debreu, "Existence of an Equilibrium for a Competitive Economy", *Econometrica* 22(3):265–290, 1954, [doi:10.2307/1907353](https://doi.org/10.2307/1907353), Sections 1–3 (pp. 266–274).
