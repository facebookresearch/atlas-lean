# Transverse homoclinic point

Let $q\ne p$ be homoclinic to a hyperbolic fixed point $p$ of a $C^1$ diffeomorphism $f:\mathbb R^d\to\mathbb R^d$. The fixed orbit $\{p\}$ is a hyperbolic periodic orbit. Its global stable and unstable manifolds $W^s(p)$ and $W^u(p)$ are injectively immersed. At $q$, write $T_q^s$ and $T_q^u$ for their tangent spaces, viewed as subspaces of $T_q\mathbb R^d$. To compute them, take local stable and unstable manifold graphs $S$ and $U$ at $p$. For all sufficiently large integers $m$, the forward tail from $f^m(q)$ stays in the local neighbourhood, as does the backward tail from $f^{-m}(q)$. Use the stable branch pulled back from $S$ at $f^m(q)$ and the unstable branch pushed forward from $U$ at $f^{-m}(q)$. In these local parametrizations the two global tangent spaces are

$$
 T_q^s=(Df^m(q))^{-1}T_{f^m(q)}S,\qquad
 T_q^u=Df^m(f^{-m}(q))\,T_{f^{-m}(q)}U.
$$

Because the formulas compute the tangent spaces of the immersed global manifolds at $q$, neither the choice of sufficiently large $m$ nor the choice of local graphs changes the resulting subspaces. The homoclinic point is **transverse** when $T_q^s+T_q^u=\mathbb R^d$. This tests the two transported branches, not arbitrary curves in the ambient point sets.

## Depends on

- [Homoclinic point of a diffeomorphism](homoclinic-point-of-a-diffeomorphism.md)
- [Local stable and unstable manifold graphs for a hyperbolic map](local-stable-and-unstable-manifold-graphs.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Stable and unstable manifolds by exponential convergence of iterates](stable-and-unstable-manifolds-by-iteration.md)

## Expansion

- Derivatives of the transported local graph parametrizations.
- Compatibility of the branch tangents when the tail iterate is increased.

## Sources

- *Encyclopedia of Mathematics*, “Transversality”, item b), revision 49026 (6 June 2020), for the tangent-space sum defining transversality of submanifolds at an intersection point (not read; unverified).
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=344), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §13.2, p. 333, for the transverse homoclinic setting; §10.4, Theorems 10.5–10.6, p. 288, for the local graph statements.
- S. Crovisier, *Perturbation de la dynamique de difféomorphismes en topologie C¹* (habilitation memoir), arXiv:0912.2896v1 (15 Dec 2009), Chapter 1, §1.4 "Hyperbolicité", p. 23, the paragraph after (1.4.1) (stable and unstable manifolds of a point of a hyperbolic set are injectively immersed submanifolds tangent to E^s and E^u), and §1.5 "Classes homoclines", p. 24, first paragraph (transverse intersection points of the stable and unstable manifolds of a hyperbolic periodic orbit).
