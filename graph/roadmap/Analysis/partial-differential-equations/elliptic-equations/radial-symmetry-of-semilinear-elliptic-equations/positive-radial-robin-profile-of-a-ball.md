# The positive radial Robin profile of a ball in three dimensions

Let $R>0$, $B=B(0,R)\subset\mathbb R^3$ and $S=\partial B$, and let $b$ be real. Define a function $w$ on $\mathbb R^3$ and a number $\lambda$ as follows.

- For $b=0$ let $w=1$ and $\lambda=0$.
- For $b>0$ let $z\in(0,\pi)$ be the [root](roots-of-the-robin-ball-equations.md) of $z\cot z=1-bR$, and put $\kappa=z/R$, $w(x)=\sin(\kappa|x|)/|x|$ for $x\ne0$, $w(0)=\kappa$ and $\lambda=\kappa^2$.
- For $b<0$ let $z>0$ be the root of $z\coth z=1-bR$, and put $\kappa=z/R$, $w(x)=\sinh(\kappa|x|)/|x|$ for $x\ne0$, $w(0)=\kappa$ and $\lambda=-\kappa^2$.

Then:

1. $w$ is smooth on $\mathbb R^3$, radial, and strictly positive on $\overline B$.
2. $-\Delta w=\lambda w$ on $\mathbb R^3$, and $\partial_nw+bw=0$ on $S$ for the outward normal $n$.

## Depends on

- [Roots of the Robin equations for the first eigenvalue of a ball](roots-of-the-robin-ball-equations.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Euclidean Laplacian in terms of the radial profile](../../../potential-theory/fundamental-solutions-of-the-laplacian/laplacian-in-terms-of-the-radial-profile.md), for $n=3$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
