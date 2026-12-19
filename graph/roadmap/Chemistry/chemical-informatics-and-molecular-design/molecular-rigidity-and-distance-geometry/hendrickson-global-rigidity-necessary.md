# Hendrickson Necessary Conditions for Unique Realization

A graph on at least $d+2$ vertices that is generically globally rigid in $\mathbb{R}^d$ must be $(d+1)$-connected and redundantly rigid; these conditions are also sufficient when $d\le 2$ but not when $d=3$.

Let $d\ge 1$ and let $G=(V,E)$ be a finite simple graph with $|V|\ge d+2$. A placement $p:V\to\mathbb{R}^d$ is generic if its coordinates are algebraically independent over $\mathbb{Q}$. The framework $(G,p)$ is globally rigid if every $q:V\to\mathbb{R}^d$ with $\|q(u)-q(v)\|=\|p(u)-p(v)\|$ for all $uv\in E$ satisfies $\|q(x)-q(y)\|=\|p(x)-p(y)\|$ for all $x,y\in V$. $G$ is $(d+1)$-connected if $G-X$ is connected for every $X\subseteq V$ with $|X|\le d$, and $(G,p)$ is redundantly rigid if $(G-e,p)$ is rigid for every $e\in E$.

**Theorem.** If $p$ is generic and $(G,p)$ is globally rigid in $\mathbb{R}^d$, then $G$ is $(d+1)$-connected and $(G,p)$ is redundantly rigid; since rigidity is generic, $G-e$ is generically rigid for every $e\in E$. Conversely, for $d=1$ a 2-connected graph is generically globally rigid, and for $d=2$ a 3-connected redundantly rigid graph is generically globally rigid. For $d=3$ the converse fails: the complete bipartite graph $K_{5,5}$ is 5-connected and generically redundantly rigid in $\mathbb{R}^3$ but not generically globally rigid.

## Context

Unique realizability from distances is the question behind determining a molecular conformation from a complete set of measured distances. Hendrickson's conditions are the basic obstructions, and their failure to suffice in three-space shows that uniqueness there is subtler than in the plane.

## Depends on

- [Asimow-Roth Theorem on Rigidity of Generic Frameworks](asimow-roth-generic-rigidity.md)
- [Jackson-Jordan Characterization of Planar Global Rigidity](jackson-jordan-planar-global-rigidity.md)

## Proof depends on

- [Asimow-Roth Theorem on Rigidity of Generic Frameworks](asimow-roth-generic-rigidity.md)
- [Jackson-Jordan Characterization of Planar Global Rigidity](jackson-jordan-planar-global-rigidity.md)

## Expansion

Connectivity: a separating set $X$ with $|X|\le d$ lies in an affine hyperplane, and reflecting one component of $G-X$ in it preserves all edge lengths; genericity makes the result non-congruent since $|V|\ge d+2$. Redundancy: if $(G-e,p)$ is flexible, then near a generic point the configuration space of $G-e$ modulo Euclidean motions is a smooth compact manifold of positive dimension, and the squared length of $e$ restricted to its component through $p$ takes the value at $p$ again at a non-congruent configuration, by a degree or critical-point argument using regular values. The converse for $d=1$ is elementary, for $d=2$ it is the Jackson-Jordan theorem, and the $K_{5,5}$ example is due to Connelly. Needed sub-lemmas: Sard's theorem and regular values of the edge function, compactness of the quotient configuration space, generic rigidity via Asimow-Roth, and the reflection construction.

## Sources

- [B. Hendrickson, Conditions for unique graph realizations, SIAM Journal on Computing 21 (1992) 65-84](https://doi.org/10.1137/0221008)
