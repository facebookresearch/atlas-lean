# Stability of a biochemical cycle

Consider the biochemical cycle (1) of Arcak and Sontag on the nonnegative orthant $[0,\infty)^n$, with $n\ge 3$. For state $x=(x_1,\ldots,x_n)$ and scalar functions $f_i,g_i$ of the individual coordinates, the equations are

$$
\dot x_1=-f_1(x_1)+g_n(x_n),\qquad
\dot x_i=-f_i(x_i)+g_{i-1}(x_{i-1})\quad (2\le i\le n).
$$

Assume the sign, unique-equilibrium and sector hypotheses (A1)–(A3) of Corollary 4, with sector constants $\gamma_i$. If

$$
\prod_{i=1}^n \gamma_i < \sec(\pi/n)^n,
$$

then the equilibrium is asymptotically stable. Under the additional growth condition (52), it is globally asymptotically stable on the nonnegative orthant.

## Depends on

- [Secant condition for a cyclic matrix](../is-diagonally-stable-cyclic-matrix-iff.md)
- [Global asymptotic stability relative to a domain](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-globally-asymptotically-stable.md)

## Proof depends on

- [Weighted storage for a negative-feedback cycle](weighted-storage.md)

## Expansion

1. The precise sign, unique-equilibrium and sector assumptions (A1)–(A3) on the biochemical cycle, and the growth condition (52).
2. The passive representation of the cycle about its equilibrium, with the stated sector gains.
3. Asymptotic stability in the original coordinates, including global attraction on the orthant under (52).

## Sources

- M. Arcak and E. D. Sontag, Diagonal stability of a class of cyclic systems and its connection with the secant criterion, Automatica 42 (2006), 1531–1537, Corollary 4. <https://doi.org/10.1016/j.automatica.2006.04.009>
