# Geiringer-Laman Theorem on Generic Planar Rigidity

A graph is generically minimally rigid as a bar-joint framework in the plane exactly when it has $2|V|-3$ edges and every set of $k\ge 2$ vertices spans at most $2k-3$ edges, so generic planar rigidity is a purely combinatorial property.

Let $G=(V,E)$ be a finite simple graph with $|V|\ge 2$. A placement $p:V\to\mathbb{R}^2$ is generic if its $2|V|$ coordinates are algebraically independent over $\mathbb{Q}$. The framework $(G,p)$ is rigid if there is a neighborhood $U$ of $p$ in $(\mathbb{R}^2)^V$ such that every $q\in U$ with $\|q(u)-q(v)\|=\|p(u)-p(v)\|$ for all $uv\in E$ satisfies $\|q(x)-q(y)\|=\|p(x)-p(y)\|$ for all $x,y\in V$. The graph $G$ is generically rigid if $(G,p)$ is rigid for some generic $p$ (rigidity is then the same at every generic placement), and generically minimally rigid if it is generically rigid while $G-e$ is not generically rigid for any $e\in E$. For $X\subseteq V$ let $E(X)$ be the set of edges with both endpoints in $X$.

**Theorem.** $G$ is generically minimally rigid in $\mathbb{R}^2$ if and only if

$$
|E|=2|V|-3 \qquad\text{and}\qquad |E(X)|\le 2|X|-3 \quad\text{for every } X\subseteq V \text{ with } |X|\ge 2 .
$$

Consequently $G$ is generically rigid in $\mathbb{R}^2$ if and only if it has a spanning subgraph satisfying both conditions, and the edge sets $F\subseteq E$ with $|F\cap E(X)|\le 2|X|-3$ for all $X\subseteq V$ with $|X|\ge 2$ are exactly the independent sets of the generic planar rigidity matroid of $G$.

## Context

Proved by Hilda Pollaczek-Geiringer in 1927 and rediscovered by Laman in 1970, this theorem turns planar rigidity into a sparsity count. It underlies constraint counting for two-dimensional network glasses and the pebble-game algorithms used to find rigid clusters in molecular networks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Necessity: at a generic placement rigidity coincides with infinitesimal rigidity, so a generically minimally rigid graph has a rigidity matrix with $|E|$ independent rows of rank $2|V|-3$; the rows of $E(X)$ are independent in the rigidity matrix of the induced subframework on $X$, whose rank is at most $2|X|-3$ because the plane has a three-dimensional space of trivial infinitesimal motions. Sufficiency is by induction on $|V|$: the count forces a vertex of degree $2$ or $3$; a degree-$2$ vertex is deleted directly, while for a degree-$3$ vertex a submodularity argument on tight sets finds a non-adjacent pair of its neighbors whose joining edge preserves the count after deletion. One then shows that the inverse Henneberg moves (vertex addition and edge splitting) preserve infinitesimal rigidity at generic placements. Needed sub-lemmas: the rigidity matrix and its kernel of trivial motions, equivalence of rigidity and infinitesimal rigidity at generic points, Zariski-openness of maximal rank, the union-intersection lemma for tight sets, and the rank lemmas for the two Henneberg moves.

## Sources

- [G. Laman, On graphs and rigidity of plane skeletal structures, Journal of Engineering Mathematics 4 (1970) 331-340](https://doi.org/10.1007/BF01534980)
