# Time variation of moving-ball volumes

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a smooth (infinitely differentiable) motion of $N$ centers in $\mathbb R^m$ for $0\le t\le 1$, with fixed positive radii $r_i$. At an interior time $0<t<1$ when the centers are pairwise distinct, the union volume is differentiable in $t$. Write $V(t)$ for the $m$-dimensional volume of the union of the closed balls with centers $c_i(t)$ and radii $r_i$, and $d_{ij}(t)=\|c_i(t)-c_j(t)\|$. With the Dirichlet–Voronoi walls $\widetilde W_{ij}$ of Csikós evaluated at time $t$,

$$
V'(t)=\sum_{1\le i<j\le N} d_{ij}'(t)\,\operatorname{Vol}_{m-1}(\widetilde W_{ij}),
$$

where the wall measure is Euclidean volume in the equal-power hyperplane.

## Depends on

- [Euclidean volume](../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), in the ambient space and in the wall hyperplanes.
- [Truncated walls of power cells](truncated-walls-of-power-cells.md), for Csikós's Dirichlet–Voronoi walls.

## Expansion

Record the fixed-radius wall formula with the precise cell convention for walls incident to cells of empty interior, including configurations with a tie of three or more powers along a hyperplane. For the union, Csikós takes the closure of the strict nearest-point region before truncating; §3 defines his wall as the intersection of two cells truncated in this way. Break out the boundary-flux formula (1) and the use of the divergence theorem to replace the spherical boundary integrals by wall integrals in the proof of (3). For the intersection, record the corresponding wall convention and the sign from property (iv) of the nearest- and farthest-point diagrams in Bezdek and Connelly.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, pp. 225–226 (wall definitions and property (iv)); §5, pp. 227–228, Theorem 2 and its proof.
- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, journal PDF: §1, p. 449 (positive radii); §2, pp. 451–452, Theorem 2.3 and equation (1); §3, p. 453 (Dirichlet–Voronoi cells and walls); §4, pp. 453–454, Theorem 4.1, equation (3) and its proof.
