# Order preservation and convex-hull contraction in Hegselmann–Krause dynamics

In the synchronous Hegselmann–Krause model with one-dimensional opinions, the convex hull of the opinion profile is nested nonincreasing in time, groups separated by more than $\varepsilon$ stay decoupled forever, and the linear ordering of agents is preserved at every step.

## Statement

Let $(x(t))_{t \ge 0}$ be any trajectory of the $n$-agent synchronous Hegselmann–Krause model in $\mathbb{R}$ (opinions of dimension $d = 1$) with confidence radius $\varepsilon > 0$.

1. (**Convex-hull nesting.**) For every $t \ge 0$,

    $$
    \operatorname{conv}\bigl\{x_1(t + 1), \dots, x_n(t + 1)\bigr\} \subseteq \operatorname{conv}\bigl\{x_1(t), \dots, x_n(t)\bigr\}.
    $$

2. (**Permanent separation of distant components.**) If $\{1, \dots, n\} = C_1 \sqcup C_2$ is a partition whose convex hulls $K_1(t) = \operatorname{conv}\{x_i(t) : i \in C_1\}$ and $K_2(t) = \operatorname{conv}\{x_j(t) : j \in C_2\}$ satisfy $\operatorname{dist}(K_1(t), K_2(t)) > \varepsilon$ (for instance, if $\max_{i \in C_1} x_i(t) + \varepsilon < \min_{j \in C_2} x_j(t)$), then no edge ever joins $C_1$ and $C_2$ at any time $s \ge t$, and $C_1$ and $C_2$ evolve independently thereafter.
3. (**Order preservation.**) If $x_i(t) \le x_j(t)$, then $x_i(t + 1) \le x_j(t + 1)$; by induction, $x_i(0) \le x_j(0)$ implies $x_i(t) \le x_j(t)$ for all $t \ge 0$.

## Proof idea

Each updated point $x_i(t + 1)$ is a convex combination of $\{x_j(t) : j \in N_i(t)\}$, immediately proving convex-hull nesting and permanent separation of subsets whose convex hulls lie at distance $> \varepsilon$. For $d = 1$, assume $x_i(t) \le x_j(t)$ and partition $N_i(t) \cup N_j(t)$ into $L = N_i(t) \setminus N_j(t)$, $M = N_i(t) \cap N_j(t)$, and $R = N_j(t) \setminus N_i(t)$. Every $a \in L$ satisfies $x_a(t) < x_j(t) - \varepsilon$, every $b \in M$ lies in $[x_j(t) - \varepsilon, x_i(t) + \varepsilon]$, and every $c \in R$ satisfies $x_c(t) > x_i(t) + \varepsilon$, so $x_a(t) < x_b(t) < x_c(t)$ for all $a \in L, b \in M, c \in R$. Since $x_i(t + 1)$ averages over $L \cup M$ while $x_j(t + 1)$ averages over $M \cup R$, monotonicity of averages under replacing smaller elements by larger ones yields $x_i(t + 1) \le x_j(t + 1)$.

## Depends on

- [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-bounded-confidence-model.md)

## Proof depends on

- [Hegselmann–Krause bounded-confidence opinion model](hegselmann-krause-bounded-confidence-model.md)

## Expansion

Derived here, not stated in the cited sources:

For opinions in $\mathbb{R}^d$ with $d \ge 2$, items 1 and 2 hold with the same proof: each updated point $x_i(t + 1)$ is a convex combination of $\{x_j(t) : j \in N_i(t)\}$.

## Sources

- J. Lorenz, ["A stabilization theorem for dynamics of continuous opinions"](https://doi.org/10.1016/j.physa.2005.02.086), *Physica A* 355 (2005), no. 1, 217–223, Section 2.
- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, ["On Krause's multi-agent consensus model with state-dependent connectivity"](https://doi.org/10.1109/TAC.2009.2024564), *IEEE Transactions on Automatic Control* 54 (2009), no. 11, 2586–2597, Propositions 1 and 2 (one-dimensional permanent separation of distant components).
