# Sharkovsky period-spectrum realization theorem

The nonempty subsets of $\mathbb{Z}_{\ge 1}$ that arise as the set $P(f)$ of minimal periods of a continuous map $f : [0, 1] \to [0, 1]$ are precisely the closed principal tails $S(m) = \{n \in \mathbb{Z}_{\ge 1} : m \succeq_S n\}$ for $m \in \mathbb{Z}_{\ge 1}$ together with the single limit tail $S(2^\infty) = \{2^j : j \in \mathbb{Z}_{\ge 0}\}$.

## Statement

Let $S \subseteq \mathbb{Z}_{\ge 1}$. There exists a continuous map $f : [0, 1] \to [0, 1]$ whose set of minimal positive periods equals $S$ if and only if either:

1. $S = S(m) = \{n \in \mathbb{Z}_{\ge 1} : m \succeq_S n\}$ for some $m \in \mathbb{Z}_{\ge 1}$, or
2. $S = S(2^\infty) = \{2^j : j \in \mathbb{Z}_{\ge 0}\}$.

In particular, every continuous self-map of $[0, 1]$ has $1 \in P(f)$ (so $S = \varnothing$ cannot occur), and having periodic points of all power-of-two periods does not force any odd period greater than $1$.

## Proof idea

Necessity follows from the intermediate value theorem applied to $f(x) - x$ (giving $1 \in P(f)$) together with Sharkovsky's forcing theorem. For sufficiency, consider the truncated tent family $T_h(x) = \min(2\min(x, 1 - x), h)$ on $[0, 1]$ for $h \in [0, 1]$. For each $m \ge 1$, let $h_m$ be the minimum over all exact $m$-cycles of the full tent $T_1$ of the cycle's maximum coordinate; since $T_h$ preserves all cycles of $T_1$ below $h$ and introduces at most one cycle hitting the plateau $h$, one obtains $P(T_{h_m}) = S(m)$, while $h_\infty = \sup_{j \ge 0} h_{2^j}$ satisfies $P(T_{h_\infty}) = S(2^\infty)$.

## Depends on

- [Sharkovsky order on the positive integers](sharkovsky-order.md)
- [Sharkovsky forcing theorem](sharkovsky-forcing-theorem.md)

## Proof depends on

- [Sharkovsky forcing theorem](sharkovsky-forcing-theorem.md)
- [The full tent and the quadratic map at four](../../low-dimensional-dynamics/finite-branch-interval-models/tent-and-quadratic-at-four.md)

## Sources

- A. N. Sharkovskiĭ, "On cycles and the structure of a continuous mapping", *Ukrainskiĭ Mat. Zh.* 17 (1965), no. 3, 104–111.
- K. Burns and B. Hasselblatt, ["The Sharkovsky Theorem: A Natural Direct Proof"](https://doi.org/10.4169/amer.math.monthly.118.03.229), *American Mathematical Monthly* 118 (2011), no. 3, 229–244, Theorem 1.2 and Section 5.
- L. Alsedà, J. Llibre, and M. Misiurewicz, [*Combinatorial Dynamics and Entropy in Dimension One*](https://doi.org/10.1142/4205), 2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.2.
