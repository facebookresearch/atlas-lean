# Jackson-Jordan Characterization of Planar Global Rigidity

A graph on at least four vertices is generically globally rigid in the plane exactly when it is 3-connected and redundantly rigid, which confirms Hendrickson's conjecture in dimension two.

Let $G=(V,E)$ be a finite simple graph. For $p:V\to\mathbb{R}^2$ the framework $(G,p)$ is globally rigid if every $q:V\to\mathbb{R}^2$ with $\|q(u)-q(v)\|=\|p(u)-p(v)\|$ for all $uv\in E$ satisfies $\|q(x)-q(y)\|=\|p(x)-p(y)\|$ for all $x,y\in V$. A placement is generic if its coordinates are algebraically independent over $\mathbb{Q}$. $G$ is generically globally rigid in $\mathbb{R}^2$ if $(G,p)$ is globally rigid for every generic $p$; generically rigid if $(G,p)$ is (locally) rigid for a generic $p$; redundantly rigid if $G-e$ is generically rigid for every $e\in E$; and 3-connected if $|V|\ge 4$ and $G-X$ is connected for every $X\subseteq V$ with $|X|\le 2$.

**Theorem.** Let $|V|\ge 4$. Then $G$ is generically globally rigid in $\mathbb{R}^2$ if and only if $G$ is 3-connected and redundantly rigid in $\mathbb{R}^2$. Moreover, if $(G,p)$ is globally rigid for one generic $p$, then it is globally rigid for every generic $p$. For $|V|\le 3$, $G$ is generically globally rigid if and only if it is complete.

## Context

Global rigidity is uniqueness of a realization from edge lengths, the question behind reconstructing molecular and sensor-network geometry from distance data. This theorem gives a polynomial-time combinatorial test for unique planar realizability.

## Depends on

None.

## Proof depends on

- [Geiringer-Laman Theorem on Generic Planar Rigidity](laman-generic-planar-rigidity.md)
- [Asimow-Roth Theorem on Rigidity of Generic Frameworks](asimow-roth-generic-rigidity.md)

## Expansion

Necessity is Hendrickson's theorem: a separating pair lets one component be reflected in the line through the pair, and a generic flexible edge-deleted framework has a compact positive-dimensional configuration space on which the length of the deleted edge takes its value at a non-congruent configuration. For sufficiency, Jackson and Jordan show that a 3-connected redundantly rigid graph has a connected planar rigidity matroid, and that every 3-connected graph with connected rigidity matroid on at least four vertices arises from $K_4$ by edge additions and 1-extensions (Henneberg type II moves) staying in the class, using ear decompositions of the rigidity matroid and the existence of admissible degree-three vertices. Connelly's stress-matrix criterion then shows that $K_4$ is generically globally rigid and that edge additions and generic 1-extensions preserve generic global rigidity. Needed prerequisites: the Laman description of the planar rigidity matroid, matroid connectivity and ear decompositions, Connelly's equilibrium-stress sufficient condition, and Hendrickson's necessity lemmas.

## Sources

- [B. Jackson, T. Jordan, Connected rigidity matroids and unique realizations of graphs, Journal of Combinatorial Theory Series B 94 (2005) 1-29](https://doi.org/10.1016/j.jctb.2004.11.002)
