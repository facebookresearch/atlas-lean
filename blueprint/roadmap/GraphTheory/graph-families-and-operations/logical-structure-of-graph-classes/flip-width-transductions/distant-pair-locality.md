# Locality on distant pairs of colored vertices

Fix a quantifier rank $q\ge 0$ and a palette of $m\ge 1$ colors. There is a computable bound $T_q(m)$ with the following property. For every first-order formula $\psi(x,y)$ of rank $q$ over adjacency and the unary color predicates, there is a finite label set $L_\psi$ of size at most $T_q(m)$. In each finite $m$-colored graph $K$ there are a labeling $\lambda:V(K)\to L_\psi$ and a relation $R_K\subseteq L_\psi\times L_\psi$ such that, whenever $\operatorname{dist}_K(u,v)>2^q$,

$$
K\models\psi(u,v)\quad\Longleftrightarrow\quad (\lambda(u),\lambda(v))\in R_K.
$$

Vertices in different components have infinite distance. The relation may depend on the whole graph and need not be symmetric. No assertion is made for pairs at distance exactly $2^q$.

## Depends on

- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)
- [Quantifier rank and the Ehrenfeucht–Fraïssé game](../../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Expansion

Separate the finite count of rank-$q$ unary types in the colored signature from the locality argument for a pair of marked vertices. The latter must show that two ordered pairs in the same graph with matching endpoint labels agree on $\psi$ when both distances exceed $2^q$. An unspecified locality radius would not give the stated flip-width bound.

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Section 8.3 (“Locality”) and Appendix H, Fact H.1 and the definition immediately before it.
