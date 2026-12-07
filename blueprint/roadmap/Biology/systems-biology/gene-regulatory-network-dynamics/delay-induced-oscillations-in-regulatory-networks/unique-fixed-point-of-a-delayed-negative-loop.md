# Unique fixed point of a delayed negative loop

This page is about regulatory systems whose interaction graph is one negative feedback loop through $n$ components, with one interaction delayed. It asks how many steady states such a system has.

**Setting.** Consider an $n$-component regulatory system with state $x = (x_1, \dots, x_n)$. Its components are monotone in each regulator (each interaction is purely activating or purely inhibiting) and its solutions are bounded. Its interaction graph is a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$: each edge is activating or inhibiting, and the product of edge signs is negative. One interaction of the loop acts with a delay $\tau \ge 0$, e.g. $\dot x_1 = f_1(x_1, x_n(t-\tau))$ and $\dot x_i = f_i(x_i, x_{i-1})$ for $i = 2, \dots, n$. A fixed point is a constant solution $x^*$, that is, a state with $f_i(x^*) = 0$ for every $i$.

**Theorem.** For a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$ (product of edge signs negative) with one delayed interaction, the fixed point is unique.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Radde, "The impact of time delays on the robustness of biological oscillators and the effect of bifurcations on the inverse problem", EURASIP Journal on Bioinformatics and Systems Biology 2009 (2009) 327503, Section 2.3, text before Theorem 2, <https://doi.org/10.1155/2009/327503>, PMCID PMC3192793.
