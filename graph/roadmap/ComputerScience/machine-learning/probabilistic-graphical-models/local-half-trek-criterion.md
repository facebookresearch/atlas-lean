# Local half-trek criterion at a vertex

In a mixed graph $G=(V,D,B)$, write $\operatorname{pa}(v)=\{p\in V:p\to v\in D\}$ and $\operatorname{sib}(v)=\{w\in V:w\leftrightarrow v\in B\}$. A half-trek from $y$ to $p$ consists of a directed walk $x_0\to\cdots\to x_k=p$, with either $x_0=y$ or an initial bidirected edge $y\leftrightarrow x_0$. The integer $k$ is nonnegative; for $k=0$ the directed walk is just $x_0=p$. Vertices may repeat within the walk. The left side is $\{y\}$ and the right side is $\{x_0,\ldots,x_k\}$. A set $Y\subseteq V$ meets the local half-trek criterion at $v\in V$ if $Y$ excludes $v$ and its siblings, and there is a bijection from $Y$ to $\operatorname{pa}(v)$ together with a half-trek from each $y\in Y$ to its assigned parent, with pairwise disjoint right sides. The left sides are disjoint because the sources are distinct; a left side may intersect another half-trek's right side. When $\operatorname{pa}(v)$ is empty, the empty set meets the criterion.

## Depends on

- [Covariance parametrization of a mixed-graph linear structural equation model](mixed-graph-sem-covariance.md)

## Proof depends on

None.

## Sources

- R. Foygel, J. Draisma, and M. Drton, "Half-trek criterion for generic identifiability of linear structural equation models", Annals of Statistics 40 (2012), 1682–1713, doi:10.1214/12-AOS1012, Section 2, definitions of half-treks and sided intersection; Section 3, Definition 4.
