# Coaxal circles criterion

Let $\omega_1, \omega_2, \omega_3$ be circles in the Euclidean plane with pairwise distinct centers $O_1, O_2, O_3$ and positive radii, let $\Pi_i$ be the power function of $\omega_i$, $\Pi_i(X) = |X O_i|^2 - r_i^2$, and let $L_{ij} = \{X : \Pi_i(X) = \Pi_j(X)\}$ be the radical axis of $\omega_i$ and $\omega_j$. The following are equivalent:

1. $L_{12} = L_{13} = L_{23}$ (the three circles are *coaxal*);
2. $L_{12} = L_{13}$;
3. there are real numbers $\lambda_1, \lambda_2, \lambda_3$, not all zero, with $\lambda_1 + \lambda_2 + \lambda_3 = 0$ and

$$\lambda_1 \Pi_1(X) + \lambda_2 \Pi_2(X) + \lambda_3 \Pi_3(X) = 0 \quad \text{for every point } X.$$

When they hold, every $\lambda_i$ in condition 3 is nonzero and the centers $O_1, O_2, O_3$ are collinear, since $\lambda_1 O_1 + \lambda_2 O_2 + \lambda_3 O_3 = 0$.

Condition 3 says that the power function of each circle is an affine combination of those of the other two: the circles lie in one pencil of circles. Proof sketch: $\Pi_i - \Pi_j$ is a nonconstant affine function whose zero set is the line $L_{ij}$; two affine functions with the same zero line are proportional, which gives 1 ⇒ 3, and a point of $L_{12}$ with $\Pi_1 = \Pi_2$ satisfies $\Pi_3 = \Pi_1$ under 3, which gives 3 ⇒ 2; 2 ⇒ 1 because a point with $\Pi_1 = \Pi_2 = \Pi_3$ lies on all three axes.

## Depends on

None among the pages; the power functions and radical axes are defined in the statement.

## Proof depends on

- [Radical axis theorem](radical-axis-theorem.md): each $L_{ij}$ is a line, the zero set of the nonconstant affine function $\Pi_i - \Pi_j$.

## Sources

- K. S. Kedlaya, *Geometry Unbound*, version of 18 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 6.2 (coaxial families, after Corollary 6.2.2).
- *Pencil (geometry)*, Wikipedia, https://en.wikipedia.org/wiki/Pencil_(geometry), section "Pencil of circles" (pencils as families with a common radical axis, and the description by linear combinations of circle equations).
