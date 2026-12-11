# Optimal menus contain at most two informative experiments

Let $u_1, u_2 > 0$.

1. Let $0 = g_0 < g_1 < \dots < g_n = 1$ be a grid, $0 < m < n$, and $c_k, d_k, e \in \mathbb{R}$. If $\sum_{k=0}^n c_kq(g_k)$ attains its maximum over the functions $q$ on the grid that are nondecreasing, satisfy $q(g_0) = -u_2$, $q(g_m) = u_1 - u_2$, $q(g_n) = u_1$ and $\sum_{k=0}^n d_kq(g_k) = e$, then some maximizer takes at most two values in $(-u_2, u_1)$.
2. In [selling information with binary states and actions](selling-information-with-binary-states-and-actions.md) with a continuum of types, some optimal menu offers at most two informative experiments.

## Proof

For 1, write $\hat q_l = q(g_l) - q(g_{l-1}) \ge 0$ for $l = 1, \dots, n$, so that $q(g_k) = -u_2 + \sum_{l \le k}\hat q_l$. The constraints become $\sum_{l \le m}\hat q_l = u_1$, $\sum_{m < l \le n}\hat q_l = u_2$ and $\sum_{l=1}^n\hat q_l\sum_{k \ge l}d_k = e + u_2\sum_k d_k$, that is $L\hat q = b$ for a linear map $L : \mathbb{R}^n \to \mathbb{R}^3$ and some $b$, and the objective is a linear function of $\hat q$ plus a constant; this correspondence between feasible $q$ and feasible $\hat q \ge 0$ is a bijection. Since the negated objective attains its minimum, [some minimizer is basic](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md): the only $d$ with $Ld = 0$ vanishing off the support of $\hat q$ is $0$. So the vectors $Le_l$ for $l$ in the support are linearly independent in $\mathbb{R}^3$, and the support has at most three elements. The corresponding $q$ is nondecreasing with at most three jumps, so it takes at most four values, two of which are $q(g_0) = -u_2$ and $q(g_n) = u_1$; the others lie in $(-u_2, u_1)$. The proof above covers item 1.

## Depends on

- [Selling information with binary states and actions](selling-information-with-binary-states-and-actions.md)

## Proof depends on

- [A linear program attaining its minimum attains it at a basic point](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md)

## Sources

- D. Bergemann, A. Bonatti and A. Smolin, "The design and price of information", *American Economic Review* 108(1) (2018), 1–48, <https://doi.org/10.1257/aer.20161079>: Section III.C, Proposition 4 (Cardinality of the Optimal Menu) and its proof in the Appendix. There the seller's problem (26) with types on a finite grid is reduced, using the implementability conditions, transfers from the envelope formula and a type $\theta_I$ that buys $\bar E$, to a linear program in the increments of $q$ with three equality constraints, which is item 1; the values $-u_2$ and $u_1$ are the uninformative experiments. For item 2 the source approximates the type distribution by discrete ones and uses compactness of the set of profits of two-item menus.
