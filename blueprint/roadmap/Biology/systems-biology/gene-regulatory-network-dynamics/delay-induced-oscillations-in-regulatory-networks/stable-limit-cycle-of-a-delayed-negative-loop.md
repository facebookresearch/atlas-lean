# Stable limit cycle of a delayed negative loop

This page is about regulatory systems whose interaction graph is one negative feedback loop through $n$ components, with one interaction delayed. It asks what the system does in the long run when its steady state has lost stability.

**Setting.** Consider an $n$-component regulatory system with state $x = (x_1, \dots, x_n)$. Its components are monotone in each regulator (each interaction is purely activating or purely inhibiting) and its solutions are bounded. Its interaction graph is a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$: each edge is activating or inhibiting, and the product of edge signs is negative. One interaction of the loop acts with a delay $\tau \ge 0$, e.g. $\dot x_1 = f_1(x_1, x_n(t-\tau))$ and $\dot x_i = f_i(x_i, x_{i-1})$ for $i = 2, \dots, n$. Such a system has exactly one fixed point $x^*$, a constant solution with $f_i(x^*) = 0$ for every $i$.

At $x^*$, let $a_{ii} = \partial f_i / \partial x_i$ be the self-regulation entries of the Jacobian. Let $b_1 = \partial f_1 / \partial x_n$ (in the delayed argument) and $b_i = \partial f_i / \partial x_{i-1}$ for $i \ge 2$ be the loop-edge entries, all evaluated at $x^*$. Linearizing about $x^*$ gives the characteristic equation

$$\Delta(\lambda, \tau) = \prod_{i=1}^{n} (\lambda - a_{ii}) - \Big(\prod_{i=1}^{n} b_i\Big) e^{-\lambda\tau} = 0.$$

The fixed point is destabilized (unstable) when some root $\lambda$ of $\Delta(\cdot, \tau)$ has positive real part. A stable limit cycle is a non-constant periodic solution that attracts the solutions near it.

**Theorem.** For a single negative feedback loop $x_1 \to x_2 \to \cdots \to x_n \to x_1$ (product of edge signs negative) with one delayed interaction, when the fixed point is destabilized a stable limit cycle exists.

## Depends on

- [Unique fixed point of a delayed negative loop](unique-fixed-point-of-a-delayed-negative-loop.md)

## Proof depends on

- [Unique fixed point of a delayed negative loop](unique-fixed-point-of-a-delayed-negative-loop.md)

## Expansion

The extension of the Poincaré–Bendixson theorem to monotone cyclic feedback systems turns local instability of the unique fixed point into global convergence to a periodic orbit.

## Sources

- N. Radde, "The impact of time delays on the robustness of biological oscillators and the effect of bifurcations on the inverse problem", EURASIP Journal on Bioinformatics and Systems Biology 2009 (2009) 327503, Section 2.3, text before Theorem 2, <https://doi.org/10.1155/2009/327503>, PMCID PMC3192793.
