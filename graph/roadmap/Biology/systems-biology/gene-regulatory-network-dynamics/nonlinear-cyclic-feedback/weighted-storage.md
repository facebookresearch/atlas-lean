# Weighted storage for a negative-feedback cycle

Let $n\ge 3$. Connect blocks $H_1,\ldots,H_n$ with real inputs $u_i$ and outputs $y_i$ by

$$
u_1=-y_n,\qquad u_i=y_{i-1}\quad (2\le i\le n).
$$

For each $i$, let $\gamma_i>0$. Each dynamic block has a $C^1$ storage function $V_i$ satisfying the output strict passivity inequality $\dot V_i\le -y_i^2+\gamma_i u_i y_i$ along its trajectories. A block may instead be a static nonlinearity satisfying $0\le -y_i^2+\gamma_i u_i y_i$; take $V_i=0$ for such a block.

If the gains satisfy the secant condition

$$
\prod_{i=1}^n \gamma_i < \sec(\pi/n)^n,
$$

then there are weights $d_1,\ldots,d_n>0$ and a constant $\varepsilon>0$ such that along every trajectory of the cycle the weighted storage satisfies

$$
V=\sum_{i=1}^n d_iV_i,\qquad
\dot V\le -\varepsilon\sum_{i=1}^n y_i^2.
$$

## Depends on

- [Secant criterion for diagonal stability of cyclic negative feedback](../is-diagonally-stable-cyclic-matrix-iff.md)

## Proof depends on

- [Cyclic matrix of a negative-feedback loop](../cyclic-matrix.md)
- [Diagonal stability](../is-diagonally-stable.md)
- [Heine–Borel theorem in Euclidean space](../../../../Topology/metric-spaces/heine-borel.md)
- [Minimum of a continuous function on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Expansion

1. Output strict passivity and storage functions for each block, and the static-block variant.

## Sources

- M. Arcak and E. D. Sontag, Diagonal stability of a class of cyclic systems and its connection with the secant criterion, Automatica 42 (2006), 1531–1537, Corollary 1. <https://doi.org/10.1016/j.automatica.2006.04.009>
