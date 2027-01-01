# Ellipsoids and diffusion tensors from late retained heat

Let $B_d$ be the Euclidean unit ball in unknown dimension $d\ge1$. Set $E=c+Q^{1/2}B_d$ with unknown real symmetric positive definite shape matrix $Q$. On all of $\mathbb R^d$ let $u_t=\operatorname{div}(D\nabla u)$ with initial temperature $\mathbf1_E$, where the unknown diffusion tensor $D$ is constant, real symmetric and positive definite. Take the whole-space heat-semigroup solution: for $t>0$, $u(t,x)=\mathbb E[\mathbf1_E(x+\sqrt{2t}\,D^{1/2}G)]$ with $G$ a standard real Gaussian vector. Observe the unnormalized retained heat $H(t)=\int_E u(t,x)\,dx$ at labeled times. There is no absorbing boundary.

Exact observations at any sequence $t_j\to\infty$ determine $d$, the volume $V$ of $E$, $\det D$, and the eigenvalues, with multiplicity, of $S=D^{-1/2}QD^{-1/2}$. The square roots of these eigenvalues are the semiaxes measured in diffusion coordinates. Once the leading power and amplitude have been found, the next **$d$** late-time coefficients suffice. If $V$ is independently supplied, the next **$d-1$** suffice. Both counts are sharp in general; with known $V$ the count at $d=1$ is already zero. An early-time limit, if available, supplies $V$ but is not needed for the first assertion.

Two models produce identical records if and only if, in the same dimension, their ellipsoids and diffusion tensors are related by translation and a simultaneous linear change of coordinates of absolute determinant one. In particular, isotropic diffusion leaves only the rigid position of the ellipsoid undetermined, whereas a known ball determines the eigenvalues of the diffusion tensor but not its orientation.

## Depends on

- [Volume of an ellipsoid](../../../../convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-ellipsoid.md): the volume $V=|B_d|\sqrt{\det Q}$ of $E$.

## Proof depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): the Gaussian kernel, transformed to the tensor $D$ by the change of variables $x=D^{1/2}z$.

## Expansion

This page keeps the recovery of $d$, $V$, $\det D$ and the spectrum of $S$ from late data, with the coefficient counts $d$ and $d-1$. A good expansion gives each other result its own planned page depending on this one:

- the sharpness of both coefficient counts;
- the classification of models with identical records (translation and a common linear change of coordinates of absolute determinant one), with the isotropic and known-ball cases;
- the early-time limit $H(0+)=V$.

It also links pages for the prerequisites the proof uses:

- the even moments $\mathbb E|G|^{2k}=2^k(d/2)_k$ of a standard Gaussian vector;
- the volume of the overlap of two unit balls at distance $\rho$;
- the beta-integral ratio giving the moments of the distance between two uniform points of the ball;
- uniqueness of an asymptotic expansion in powers of $1/t$ along a sequence $t_j\to\infty$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.18)–(3.2.24), printed pp. 111–112, for isotropic whole-space heat convolution and the Gaussian kernel. The tensor change of coordinates, pair-distance factors, recovery, ambiguity classification and sharp coefficient counts are deductions here.
