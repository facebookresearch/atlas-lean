# Sampling a manifold with perpendicular noise

Let $M\in\mathcal M(\kappa)$ have dimension $d$ in $\mathbb R^D$ and fix
$0<\sigma<\kappa$. Draw $\xi$ from Riemannian volume on $M$ divided by the
volume of $M$. For $u\in M$, write $T_uM$ for the image of the tangent
space under the derivative of the inclusion into $\mathbb R^D$.

Given $\xi=u$, draw the displacement $Z$ uniformly from the open ball of
radius $\sigma$ about zero in $(T_uM)^\perp$. Thus the observation
$Y=\xi+Z$ is conditionally uniform on the disc

$$
L_\sigma(u)=\{u+z:z\in(T_uM)^\perp,\ \|z\|<\sigma\},
$$

with uniformity measured by normalized $(D-d)$-dimensional volume.
Write $Q_M$ for the law of $Y$ and
$\mathcal Q(\kappa,\sigma)=\{Q_M:M\in\mathcal M(\kappa)\}$.
An observed sample of size $n\ge 1$ consists of $n$ independent draws
from the same $Q_M$; the points on $M$ are unobserved.

## Depends on

- [Manifolds with a lower bound on reach](manifolds-with-a-lower-bound-on-reach.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [The derivative of a map at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Orthogonal complement in a Hilbert space](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

None.

## Sources

- C. R. Genovese, M. Perone-Pacifico, I. Verdinelli and L. Wasserman,
  [*Minimax Manifold Estimation*](https://jmlr.org/papers/volume13/genovese12a/genovese12a.pdf),
  Journal of Machine Learning Research 13 (2012), §1, p. 1263; §§2.1–2.2,
  pp. 1266–1270, especially the integral for $Q_M(B)$ in the proof of
  Lemma 4, p. 1268, and (A3) and (A4), pp. 1269–1270.
