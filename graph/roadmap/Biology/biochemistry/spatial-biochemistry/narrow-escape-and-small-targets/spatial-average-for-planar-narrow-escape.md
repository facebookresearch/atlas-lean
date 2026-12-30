# Spatial average for planar narrow escape

Let $\Omega\subset\mathbb R^2$ be a bounded domain with smooth boundary and positive area $|\Omega|$.
Let $\partial\Omega_a$ be the union of $N\ge 1$ pairwise disjoint boundary arcs of positive length and
$\partial\Omega_r$ the rest of the boundary. Fix a constant $D>0$. Assume that the mixed Dirichlet–Neumann
problem with these data has exactly one [solution](solution-of-the-planar-narrow-escape-problem.md) $v$
in the indicated class on $\overline\Omega$.

**Definition.** The *spatial average* for these data is the spatial mean of that solution with respect
to planar Lebesgue measure:

$$\bar v = \frac{1}{|\Omega|}\int_\Omega v(x)\,dx .$$

## Context

In the source, $\partial\Omega_a$ is absorbing and $\partial\Omega_r$ reflecting for a Brownian particle with
diffusion coefficient $D$; $v(x)$ is called its mean first passage time from $x$, and $\bar v$ the average mean first
passage time for a uniformly distributed starting point. The source recalls, citing earlier work, that the mean
first passage time solves this problem. That identification is not stated here.

## Depends on

- [Solution of the planar narrow escape problem](solution-of-the-planar-narrow-escape-problem.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)

## Proof depends on

None.

## Expansion

The well-posedness questions concern existence and uniqueness in the specified solution class for the mixed
problem. Identifying $v$ with a mean first passage time needs reflected Brownian motion in such a domain and the
identity between its expected hitting time of $\partial\Omega_a$ and $v$.

## Sources

- S. Pillay, M. J. Ward, A. Peirce and T. Kolokolnikov, "An asymptotic analysis of the mean first passage time for narrow escape problems: Part I: Two-dimensional domains", *Multiscale Modeling & Simulation* 8(3) (2010), 803–835, <https://doi.org/10.1137/090752511>. Published version: Section 1, Eqs. (1.1)–(1.2), journal pages 803–804, including the well-separated-window regime described after (1.1).
