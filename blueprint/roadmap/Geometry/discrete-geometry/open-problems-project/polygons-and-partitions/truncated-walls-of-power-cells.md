# Truncated walls of power cells

Let $c_1,\ldots,c_N$ be pairwise distinct centers in $\mathbb R^m$, with $N\ge 1$ and positive radii $r_i$. Use the weights $r_i^2$. Write $C_i^-$ for the closed nearest-point power cell and $C_i^+$ for the closed farthest-point power cell. For distinct labels $i,j$, a center $a\in\mathbb R^m$, and a truncation radius $\rho>0$, the truncated walls are

$$
W_{ij}^{\pm}(a,\rho)=(C_i^{\pm}\cap C_j^{\pm})\cap B(a,\rho),
$$

where $B(a,\rho)$ is a closed ball and the same sign is used for both cells. Each wall lies in the hyperplane of equal power for sites $i$ and $j$; it can be empty or lower-dimensional.

For Csikós's union-volume formula, use the wall $\widetilde W_{ij}$ defined by intersecting two Dirichlet–Voronoi cells. For each label, take the closure of the region where that label's power is strictly less than the power for every other label, then intersect the closure with that label's closed ball.

## Depends on

- [Nearest-point power cells](../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md), including the equal-power hyperplane.
- [Farthest-point power cell](farthest-point-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, pp. 225–226, definitions of the cells, walls and their truncations.
- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, journal PDF, §3, p. 453, for the strict-region closure and its truncated wall.
