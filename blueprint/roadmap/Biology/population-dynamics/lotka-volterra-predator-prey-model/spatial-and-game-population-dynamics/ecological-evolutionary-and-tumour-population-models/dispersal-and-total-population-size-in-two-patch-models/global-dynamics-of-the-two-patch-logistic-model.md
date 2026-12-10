# Global dynamics of the two-patch logistic model

This page describes the long-term behaviour of all solutions with positive populations of two logistic patches coupled by symmetric dispersal. It also describes how the type of the extinction equilibrium at the origin depends on the dispersal rate.

**Model.** After rescaling patch 1 to unit growth rate and carrying capacity, two logistic subpopulations coupled by symmetric dispersal at rate $D\ge0$ satisfy

$$\dot x_1=x_1(1-x_1)+D(x_2-x_1),\qquad \dot x_2=rx_2\Big(1-\frac{x_2}k\Big)+D(x_1-x_2),$$

with relative growth rate $r>0$ and relative carrying capacity $k>0$ of patch 2. Here $x_1$ and $x_2$ are the population sizes in patch 1 and patch 2. The open first quadrant is the set where $x_1>0$ and $x_2>0$. An equilibrium in the open first quadrant is a coexistence equilibrium. For the dispersal rate $D$, $\bar x_1(D)$ and $\bar x_2(D)$ denote the coordinates of such an equilibrium in patch 1 and patch 2. The origin is the extinction equilibrium $(0,0)$. A heteroclinic orbit (or connection) from the origin to $P_3$ is an orbit that tends to the origin as $t\to-\infty$ and to $P_3$ as $t\to+\infty$.

**Theorem.** There are no periodic orbits, and a coexistence equilibrium $P_3=(\bar x_1(D),\bar x_2(D))$ in the open first quadrant is globally asymptotically stable there. If $D<r/(1+r)$ the origin is a repeller and infinitely many heteroclinic orbits join it to $P_3$; if $D>r/(1+r)$ the origin is a saddle and there is a unique heteroclinic connection (its unstable manifold) from the origin to $P_3$.

## Expansion

The Jacobian at the origin is $\begin{pmatrix}1-D&D\\D&r-D\end{pmatrix}$, whose determinant $(1-D)(r-D)-D^2=r-D(1+r)$ changes sign at $D=r/(1+r)$: below this threshold both eigenvalues are positive and orbits leave the origin almost parallel to the axes, so a small population can stay near one axis (one patch nearly empty) for a long time; above it, the origin becomes a saddle, orbits are funnelled onto its one-dimensional unstable manifold, which runs through the interior, and both patches grow together. Under demographic noise this makes stochastic extinction of a subpopulation less likely, so stronger dispersal increases metapopulation resilience even when it lowers the equilibrium total.

## Sources

- Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés and Daniel Pérez-Palau, "Optimal dispersal and diffusion-enhanced robustness in two-patch metapopulations: origin’s saddle-source nature matters", Theory in Biosciences 143 (2024), 79–95, <https://doi.org/10.1007/s12064-023-00411-2>; numbering as in arXiv:2308.01364: Theorem 2.4 (Section 2).
