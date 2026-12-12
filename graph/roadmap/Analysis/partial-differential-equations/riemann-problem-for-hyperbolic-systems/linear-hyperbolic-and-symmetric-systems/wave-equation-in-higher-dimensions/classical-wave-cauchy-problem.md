# Classical wave Cauchy problem in Euclidean space

In spatial dimension $n\ge 2$, prescribe a displacement $f$ and a velocity $g$, both real-valued on $\mathbb R^n$. A classical solution of the free wave Cauchy problem with speed one is a function $u\in C^2(\mathbb R\times\mathbb R^n)$ satisfying

$$
\partial_t^2u(t,x)=\Delta_x u(t,x),\qquad
u(0,x)=f(x),\qquad \partial_tu(0,x)=g(x).
$$

Here $\Delta_x=\sum_{j=1}^n\partial_{x_j}^2$ differentiates only in space.

## Expansion

Statement prerequisites:

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=725), UCSD lecture notes, June 9, 2003, §33.4, (33.15), p. 711, and Propositions 33.4–33.5, pp. 713, 716 (classical solutions).
- J. K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=217), UC Davis, June 18, 2014, §7.1, (7.1), p. 211 (wave operator).
