# C1 domains

An open set $\Omega\subseteq\mathbb R^n$, $n\ge 1$, is of class $C^1$ if
every $x\in\partial\Omega$ has an open neighbourhood $U$ and a homeomorphism
$\psi:Q\to U$, where

$$
Q=\{(y\prime,t)\in\mathbb R^{n-1}\times\mathbb R:\|y\prime\|<1,\ |t|<1\},
$$

such that $\psi$ and $\psi^{-1}$ are continuously differentiable on their open domains and

$$
\psi(Q\cap\{t>0\})=U\cap\Omega,\qquad
\psi(Q\cap\{t=0\})=U\cap\partial\Omega.
$$

## Construction

These local charts flatten the boundary and identify the domain with the upper half-cylinder.

## Depends on

- [Normed vector spaces](../../banach-spaces/normed-spaces/normed-space.md)
- [Topological spaces](../../../Topology/topological-spaces/topological-space.md)
- [Homeomorphisms](../../../Topology/topological-spaces/homeomorphism.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), §9.2 definition of C1 regularity before Theorem 9.7, printed p. 272.
