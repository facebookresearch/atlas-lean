# Capacitance of a sphere with small absorbing surface traps

Let $\Omega_0$ be the open unit ball in $\mathbb{R}^3$. Fix an integer $N\ge1$, radii $a_k>0$ and distinct centers
$y_k=(\sin\theta_k\cos\phi_k,\sin\theta_k\sin\phi_k,\cos\theta_k)$ on the unit sphere with $0<\theta_k<\pi$,
$k=1,\dots,N$, and take $\sigma>0$ small enough that the locally circular absorbing patches ("nanotraps")

$$\partial\Omega_k=\{(\theta,\phi):(\theta-\theta_k)^2+\sin^2\theta_k\,(\phi-\phi_k)^2\le\sigma^2a_k^2\}$$

are disjoint and lie in their coordinate neighborhoods. Let $\Gamma_a=\bigcup_{k=1}^N\partial\Omega_k$, which is
absorbing, and let $\Gamma_r$ be the rest of the sphere, which is reflecting.

**Definition.** Use the additional solution-class restriction
$v\in C^2(\mathbb R^3\setminus\overline{\Omega_0})\cap C(\mathbb R^3\setminus\Omega_0)$,
bounded near infinity, whose normal derivative extends continuously to the relative interior of $\Gamma_r$.
Let $v$ solve the exterior problem

$$\Delta v=0\ \text{in }\mathbb{R}^3\setminus\overline{\Omega_0},\qquad v=0\ \text{on }\Gamma_a,\qquad
\partial_nv=0\ \text{on the relative interior of }\Gamma_r,\qquad \lim_{R\to\infty}\int_{|y|=R}\partial_nv\,ds=-4\pi,$$

where $\partial_n$ on $|y|=R$ is the derivative along the outward radial direction. The **capacitance** $C_0$ of
the target is the constant with

$$\lim_{|y|\to\infty}v(y)=-\frac{1}{C_0}.$$

The source states this through the far-field behaviour
$v=\frac{1}{|y|}-\frac{1}{C_0}\bigl[1-\frac{p\cdot y}{|y|^3}\bigr]+\cdots$ as $|y|\to\infty$, with $p$ the
dipole moment of the target, whose displayed terms other than $-1/C_0$ tend to $0$; this page uses only the
constant term. The definition presupposes that the problem has exactly one solution bounded near infinity and that
its limit at infinity is nonzero, as the source assumes; this page does not prove either.

## Context

In the source, $C_0$ is the parameter through which the number and arrangement of the nanotraps enter its
asymptotic analysis of the mean first passage time to a small structured target in a confining domain. Those
asymptotic results are formal and are not stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

The well-posedness questions are existence and uniqueness in the specified class with these mixed boundary
conditions and flux at infinity, and the existence and nonvanishing of the limit at infinity.

## Sources

- A. E. Lindsay, A. J. Bernoff and M. J. Ward, "First passage statistics for the capture of a Brownian particle by a
  structured spherical target with multiple surface traps", *Multiscale Modeling & Simulation* 15 (2017), 74–109,
  <https://doi.org/10.1137/16M1077659>. Published version: Section 1, Eqs. (1.5a)–(1.5c) (the exterior problem and the
  definition of $C_0$ by its far-field behaviour) and Eq. (1.6) (the nanotraps), journal pages 76–77.
