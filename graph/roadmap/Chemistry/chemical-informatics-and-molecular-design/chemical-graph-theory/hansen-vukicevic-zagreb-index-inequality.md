# Hansen–Vukičević Zagreb index inequality for chemical graphs

For every chemical graph (maximum degree at most $4$) with at least one edge the first Zagreb index per vertex is at most the second Zagreb index per edge: $M_1/n\le M_2/m$. The inequality can fail for graphs with larger degrees.

Let $G=(V,E)$ be a finite simple graph with $n\ge1$ vertices, $m=|E|\ge1$ edges and degrees $d_v$. The Zagreb indices are

$$M_1(G)=\sum_{v\in V}d_v^2,\qquad M_2(G)=\sum_{uv\in E}d_ud_v.$$

If $G$ is a chemical graph, i.e. $d_v\le4$ for every $v$ (isolated vertices and several components allowed), then

$$\frac{M_1(G)}{n}\le\frac{M_2(G)}{m}.$$

Equality holds for every regular graph and for every semiregular bipartite graph without isolated vertices (each edge joins a vertex of degree $a$ to one of degree $b$), in particular for stars. The inequality is not valid for all graphs: for the disjoint union $K_{1,5}\cup K_3$ one has $M_1/n=14/3>37/8=M_2/m$.

## Context

Graduate chemical graph theory. Both indices arose in the analysis of total $\pi$-electron energy and are standard molecular descriptors. Hansen and Vukičević compared them and proved the inequality for chemical graphs; Sun and Chen proved it for graphs whose maximum and minimum degrees differ little, Stevanović studied the relation further, and counterexamples with large degree spreads show it is not universal.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Write $M_2/m-M_1/n$ as an average over edges and vertices and reduce to the degree-pair counts $m_{ij}=|\{uv\in E:\{d_u,d_v\}=\{i,j\}\}|$: since $M_1=\sum_{uv\in E}(d_u+d_v)$ and $n=n_0+\sum_{uv\in E}(1/d_u+1/d_v)$ with $n_0$ the number of isolated vertices, the claim becomes $\big(\sum_{i\le j}m_{ij}(i+j)\big)\big(\sum_{i\le j}m_{ij}\big)\le\big(\sum_{i\le j}m_{ij}\,ij\big)\big(n_0+\sum_{i\le j}m_{ij}(1/i+1/j)\big)$, an inequality between two quadratic forms in the nonnegative counts $m_{ij}$; the term $n_0$ only strengthens the right-hand side. Writing $s_{ij}=1/i+1/j$, the coefficient of $m_{ij}m_{kl}$ in the right-hand side minus the left-hand side (with $n_0=0$) is $ij\,s_{kl}+kl\,s_{ij}-(i+j)-(k+l)$ for distinct pairs and $ij\,s_{ij}-(i+j)=0$ for equal ones. For maximum degree at most $4$ only the ten pairs $1\le i\le j\le4$ occur, and checking the $45$ distinct products shows every such coefficient is nonnegative, so the difference is nonnegative for all nonnegative counts. With degree $5$ allowed the coefficient of $m_{15}m_{22}$ is $-1/5$, which the counterexample $K_{1,5}\cup K_3$ realizes. The equality cases stated are direct computations ($M_1/n=ab=M_2/m$ for $(a,b)$-semiregular bipartite graphs without isolated vertices).

## Sources

- Pierre Hansen and Damir Vukičević, *Comparing the Zagreb indices*, Croatica Chemica Acta 80(2) (2007) 165–168.
- Lingli Sun and Ting Chen, *Comparing the Zagreb indices for graphs with small difference between the maximum and minimum degrees*, Discrete Applied Mathematics 157(7) (2009) 1650–1654. <https://doi.org/10.1016/j.dam.2008.10.007>
- Sanja Stevanović, *On a Relation Between the Zagreb Indices*, Croatica Chemica Acta 84(1) (2011) 17–19. <https://doi.org/10.5562/cca1579>
