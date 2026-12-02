# Mixed Dirichlet–Neumann problem for narrow escape in a planar domain

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary and positive area $|\Omega|$. Split the
boundary as $\partial\Omega = \partial\Omega_a \cup \partial\Omega_r$, where $\partial\Omega_a$ is a union of $N\ge1$
disjoint windows $\partial\Omega_{\varepsilon_1}, \dots, \partial\Omega_{\varepsilon_N}$, each a boundary arc of
positive length, and $\partial\Omega_r$ is the rest of the boundary. Fix a constant $D>0$.

**Definition.** For these data, consider the Poisson equation with mixed Dirichlet–Neumann boundary conditions.
As an additional solution-class restriction, take $v\in C^2(\Omega)\cap C(\overline\Omega)$, with continuous first
derivatives up to the reflecting boundary locally away from the window endpoints. Require

$$\Delta v = -\frac{1}{D} \quad \text{in } \Omega, \qquad v = 0 \quad \text{on } \partial\Omega_a, \qquad \partial_n v = 0 \quad \text{on } \partial\Omega_r\text{ away from the endpoints},$$

with $\partial_n$ the outward normal derivative. For its solution $v$, the *spatial average* is

$$\bar v = \frac{1}{|\Omega|}\int_\Omega v(x)\,dx .$$

The definition presupposes that the problem has exactly one solution, as the source assumes; this page does not
prove it.

## Context

The source studies narrow-window asymptotics, including the regime of well-separated windows of length
$\varepsilon l_j$, with fixed positive length scales $l_j$ and $\varepsilon \to 0^+$. That separation describes an
asymptotic regime, not an additional restriction on the mixed boundary-value problem defined above.

In the source, $\partial\Omega_a$ is absorbing and $\partial\Omega_r$ reflecting for a Brownian particle with
diffusion coefficient $D$; $v(x)$ is called its mean first passage time from $x$, and $\bar v$ the average mean first
passage time for a uniformly distributed starting point. The source recalls, citing earlier work, that the mean
first passage time solves this problem. That identification is not stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

The well-posedness questions concern the specified solution class for the mixed problem in a smooth bounded
planar domain. Identifying $v$ with a mean first passage time needs reflected Brownian motion in such a domain and the
identity between its expected hitting time of $\partial\Omega_a$ and $v$.

## Sources

- S. Pillay, M. J. Ward, A. Peirce and T. Kolokolnikov, "An asymptotic analysis of the mean first passage time for narrow escape problems: Part I: Two-dimensional domains", *Multiscale Modeling & Simulation* 8(3) (2010), 803–835, <https://doi.org/10.1137/090752511>. Published version: Section 1, Eqs. (1.1)–(1.2), journal pages 803–804, including the well-separated-window regime described after (1.1).
