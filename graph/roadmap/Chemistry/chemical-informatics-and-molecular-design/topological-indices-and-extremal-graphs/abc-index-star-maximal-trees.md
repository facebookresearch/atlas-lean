# Furtula-Graovac-Vukicevic Star Maximality of the ABC Index

Among all trees on $n$ vertices, the star $K_{1,n-1}$ uniquely maximizes the atom-bond connectivity index, whose maximum value is therefore $\sqrt{(n-1)(n-2)}$.

Let $G=(V,E)$ be a finite simple graph without isolated vertices, with vertex degrees $d_v\ge 1$. The atom-bond connectivity index is

$$
\operatorname{ABC}(G)=\sum_{uv\in E}\sqrt{\frac{d_u+d_v-2}{d_ud_v}} .
$$

For every tree $T$ on $n\ge 2$ vertices,

$$
\operatorname{ABC}(T)\le\operatorname{ABC}(K_{1,n-1})=\sqrt{(n-1)(n-2)},
$$

with equality if and only if $T\cong K_{1,n-1}$.

## Context
The ABC index was introduced to model the heats of formation of alkanes and correlates well with thermodynamic stability of branched hydrocarbons. This theorem identifies the most branched tree as its maximizer; the same paper also determines the maximal chemical trees, those of maximum degree at most four.

## Depends on
None.

## Proof depends on
None.

## Expansion
Write $f(x,y)=\sqrt{(x+y-2)/(xy)}$ for $x,y\ge 1$. Then $f(x,1)=\sqrt{(x-1)/x}$ increases in $x$, $f(x,2)=1/\sqrt2$ is constant, and $f(x,y)$ decreases in $x$ for each fixed $y\ge 3$. If a tree is not a star it has an edge $uv$ with $d_u,d_v\ge 2$; transferring all neighbors of $v$ other than $u$ to $u$ produces a tree with the same number of vertices, and the monotonicity properties of $f$ show that the ABC index strictly increases. Iterating ends at the star, and the star's value is $(n-1)\sqrt{(n-2)/(n-1)}=\sqrt{(n-1)(n-2)}$. Prerequisites include the monotonicity lemmas for $f$, the edge-contraction-type transformation on trees with bookkeeping of the changed degrees, and a termination measure such as the number of non-pendant edges.

## Sources
- B. Furtula, A. Graovac, D. Vukicevic, Atom-bond connectivity index of trees, Discrete Applied Mathematics 157 (2009) 2828-2835. [doi:10.1016/j.dam.2009.03.004](https://doi.org/10.1016/j.dam.2009.03.004)
