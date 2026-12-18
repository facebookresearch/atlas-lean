# Arcak's theorem on pattern formation by lateral inhibition in large networks of cells

In networks of identical cells coupled by lateral inhibition, a large inhibitory gain destabilizes the homogeneous state; on bipartite contact graphs it creates two-level contrasting equilibria, and strongly monotone cell dynamics make almost every trajectory converge to an equilibrium.

Let $G$ be a connected undirected graph on $N \ge 2$ cells, so every degree $d_i \ge 1$, with weight matrix $w_{ij} = 1/d_i$ for neighbours and $0$ otherwise, and let $\lambda_N \in [-1, 1)$ be the smallest eigenvalue of $W$. Each cell is $\dot x_i = f(x_i, u_i)$, $y_i = h(x_i)$ with input $u_i = \sum_j w_{ij}y_j$, monotone with respect to its input, with globally asymptotically stable equilibria for constant inputs and a smooth, bounded, decreasing static input–output characteristic $y = T(u)$. Let $u^*$ solve $u^* = T(u^*)$.

**Theorem (Arcak 2013).** Under the hypotheses above: (i) if $\lvert T'(u^*)\rvert\,\lvert\lambda_N\rvert > 1$ the homogeneous equilibrium is unstable; (ii) if $G$ is bipartite with parts $A$ and $B$ (so $\lambda_N = -1$) and $\lvert T'(u^*)\rvert > 1$, there are equilibria at which all cells in $A$ have output $y_A$ and all cells in $B$ output $y_B$, with

$$
y_A = T(y_B), \qquad y_B = T(y_A), \qquad y_A \ne y_B ;
$$

(iii) if moreover the cell dynamics are strongly monotone, solutions are bounded and the equilibria are hyperbolic, as assumed in the source, then for almost every initial condition the solution converges to an equilibrium. Part (ii) holds because each cell's input is the common output of the other part, and the increasing map $T \circ T$ is bounded with $(T \circ T)'(u^*) > 1$, so it has fixed points on both sides of $u^*$; part (iii) uses the reversed order on one part, which makes the network cooperative.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cell models as monotone input–output systems with bounded static characteristics
2. Spectral decomposition of the contact matrix and instability of the homogeneous state
3. Two-level equilibria on bipartite graphs and generic convergence for strongly monotone networks

## Sources

- [M. Arcak, *Pattern Formation by Lateral Inhibition in Large-Scale Networks of Cells*, IEEE Trans. Automat. Control 58 (2013), 1250-1262](https://doi.org/10.1109/tac.2012.2231571)
