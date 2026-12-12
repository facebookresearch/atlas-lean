# Abeledo–Atkinson Clar–Fries LP integrality and duality theorem

The Clar number of a Kekuléan benzenoid equals the optimum of the linear-programming relaxation of the Hansen–Zheng integer program, because its constraint matrix is unimodular; LP duality then gives a min–max formula, and the Clar number never exceeds the Fries number.

Use benzenoid systems $B=(V,E)$, their hexagons $\mathcal H$ and Kekulé structures as in the [John–Sachs determinant theorem](john-sachs-determinant-theorem-for-benzenoids.md), and assume $B$ has a Kekulé structure. A *Clar set* is a set $\mathcal S\subseteq\mathcal H$ of pairwise vertex-disjoint hexagons such that $B-\bigcup_{s\in\mathcal S}V(s)$ has a perfect matching (the empty graph counts); the *Clar number* $\operatorname{Cl}(B)$ is the largest size of a Clar set. The *Fries number* $\operatorname{Fr}(B)$ is the largest number of hexagons that are $M$-alternating for a single Kekulé structure $M$. Let $\mathbf A$ be the $V\times(\mathcal H\sqcup E)$ matrix with $\mathbf A_{v,s}=1$ if $v\in V(s)$, $\mathbf A_{v,e}=1$ if $v$ is an end of $e$, and $0$ otherwise. The Hansen–Zheng program is

$$\max\Big\{\sum_{s\in\mathcal H}x_s:\ \mathbf A\binom{x}{y}=\mathbf 1,\ x\in\{0,1\}^{\mathcal H},\ y\in\{0,1\}^{E}\Big\}.$$

**Theorem.**

1. The optimum of the Hansen–Zheng program is $\operatorname{Cl}(B)$.
2. $\mathbf A$ is unimodular: it has rank $\lvert V\rvert-1$ (the black rows and the white rows have equal sums), and deleting any one row leaves a matrix of full row rank each of whose bases, that is nonsingular square submatrices of maximal size, has determinant $\pm1$. Hence every vertex of the polytope $\{(x,y)\ge0:\mathbf A(x,y)^{\mathsf T}=\mathbf 1\}$ is a $0/1$ vector, and the relaxation with $x,y\ge0$ has optimum $\operatorname{Cl}(B)$.
3. (Duality)

$$\operatorname{Cl}(B)=\min\Big\{\sum_{v\in V}w_v:\ w\in\mathbb R^V,\ \sum_{v\in V(s)}w_v\ge1\ (s\in\mathcal H),\ w_u+w_v\ge0\ (uv\in E)\Big\}.$$

4. $\operatorname{Cl}(B)\le\operatorname{Fr}(B)$.

If $B$ has no Kekulé structure, the program is infeasible, since every hexagon has a perfect matching.

## Context

Research-level mathematical chemistry and combinatorial optimization. Clar's aromatic sextet theory ranks Kekulé structures by their number of disjoint benzene rings; Hansen and Zheng introduced the integer program and observed integral LP optima, and Abeledo and Atkinson proved unimodularity, making the Clar number computable in polynomial time.

## Depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Proof depends on

None.

## Expansion

(1) A $0/1$ solution selects pairwise disjoint hexagons ($x$) and a perfect matching of the rest ($y$), since each vertex is covered exactly once. (2) The rank statement holds because the edge columns alone form the incidence matrix of a connected bipartite graph, of rank $\lvert V\rvert-1$, and every column has equally many black and white entries. Abeledo and Atkinson prove the determinant property using the planar embedding of $B$ and the fact that its bounded faces are exactly the hexagons; the Veinott–Dantzig theorem (an integral matrix of full row rank is unimodular iff $\{z\ge0:\mathbf A'z=b\}$ is integral for every integral $b$) then gives integrality, the deleted row being implied by the others when $n_{\mathrm b}=n_{\mathrm w}$. (3) is linear-programming duality for the feasible bounded program of (2): the dual variables $w_v$ are free because the primal constraints are equalities, the hexagon columns give $\sum_{v\in V(s)}w_v\ge1$ and the edge columns give $w_u+w_v\ge0$. (4) Given a maximum Clar set, take the alternating matching of each of its hexagons together with a perfect matching of the rest; each chosen hexagon is alternating for this Kekulé structure. Missing prerequisites on the graph: Clar sets, Clar and Fries numbers, unimodular matrices with the Veinott–Dantzig integrality theorem, and LP duality for equality-form programs.

## Sources

- Hernán Abeledo and Gary W. Atkinson, *Unimodularity of the Clar number problem*, Linear Algebra and its Applications 420 (2007), no. 2-3, 441–448. <https://doi.org/10.1016/j.laa.2006.07.026>
