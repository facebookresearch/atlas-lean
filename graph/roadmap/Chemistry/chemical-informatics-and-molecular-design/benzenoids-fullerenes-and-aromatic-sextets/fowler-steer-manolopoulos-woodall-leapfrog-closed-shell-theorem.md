# Fowler–Steer leapfrog principle and Manolopoulos–Woodall–Fowler closed-shell theorem for fullerenes

The leapfrog of a fullerene with $n$ vertices is a fullerene with $3n$ vertices having a Kekulé structure in which the $n$ hexagons arising from the original vertices all alternate, and its adjacency spectrum splits evenly: exactly half its eigenvalues are nonnegative, so it is closed-shell.

Use fullerenes, their faces, Kekulé structures and $M$-alternating faces as in [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md), and the Fries number of a fullerene as in [Clar sets, Clar number and Fries number](clar-set-clar-number-and-fries-number.md). For a fullerene $F$ with $n$ vertices, the *leapfrog* $L(F)$ is the plane graph whose vertices are the incident pairs $(\varphi,e)$ of a face $\varphi$ and an edge $e\subset\partial\varphi$ of $F$, with $(\varphi,e)\sim(\varphi,e')$ when $e,e'$ are consecutive edges of $\partial\varphi$, and $(\varphi,e)\sim(\varphi',e)$ when $\varphi\ne\varphi'$ are the two faces containing $e$. Equivalently, $L(F)$ is obtained by truncating every vertex of the dual triangulation $F^{*}$. Let $A$ be the adjacency matrix of $L(F)$, with [Hückel matrix](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md) $\alpha I+\beta A$ for $\beta<0$. Write the eigenvalues of $A$ as $\lambda_1\ge\dots\ge\lambda_N$, $N=3n$.

**Theorem.**

1. $L(F)$ is a fullerene with $N=3n$ vertices; each face of $F$ of size $k$ gives a face of size $k$ of $L(F)$, and each vertex of $F$ gives a hexagon.
2. The edges $(\varphi,e)(\varphi',e)$ form a perfect matching $P$ of $L(F)$ for which the $n$ hexagons coming from vertices of $F$ are all $P$-alternating and the faces coming from faces of $F$ contain no edge of $P$; so the Fries number of $L(F)$ is $n=N/3$, the largest possible.
3. (Leapfrog closed shell)

$$\lambda_{N/2}\ge0>\lambda_{N/2+1}.$$

The orbital energies $\alpha+\beta\lambda_i$ increase as the adjacency eigenvalues decrease because $\beta<0$. Thus with $N$ $\pi$ electrons the $N/2$ lowest-energy Hückel orbitals are bonding or nonbonding and the lowest unoccupied orbital is antibonding: the leapfrog is closed-shell. The same inequality holds for the leapfrog of every cubic polyhedron, and $\lambda_{N/2}=0$ can occur in that generality: the leapfrog of the tetrahedron $K_4$ (a cubic polyhedron with triangular faces, so not a fullerene) is the truncated tetrahedron, whose spectrum is $3,2,2,2,0,0,-1,-1,-1,-2,-2,-2$, so $\lambda_6=0>\lambda_7$. Whether $\lambda_{N/2}>0$ for every leapfrog fullerene is not settled by these sources. Iterating, $L^k(F)$ has $3^kn$ vertices; from the dodecahedron one gets $\mathrm C_{60}$, where in fact $\lambda_{30}>0>\lambda_{31}$.

## Context

Graduate mathematical chemistry. Fowler and Steer formulated the leapfrog principle as an electron-counting rule for carbon clusters, predicting closed-shell fullerenes $\mathrm C_{60+6k}$ ($k\ne1$); Manolopoulos, Woodall and Fowler proved that every trivalent leapfrog cluster has an antibonding lowest unoccupied orbital and a bonding or nonbonding highest occupied one, hence is closed-shell.

## Depends on

- [Fullerene graph](../../../Combinatorics/polytopes-simplicial-complexes/fullerene-polytopes-and-flat-cone-metrics/fullerene-graph.md)
- [Clar sets, Clar number and Fries number](clar-set-clar-number-and-fries-number.md)
- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Proof sketch

(1) Each vertex $(\varphi,e)$ has two neighbours around $\varphi$ and one across $e$, so $L(F)$ is cubic with $\sum_\varphi\lvert\varphi\rvert=2\lvert E(F)\rvert=3n$ vertices; its faces are the $\lvert\varphi\rvert$-cycles around faces of $F$ and the hexagons around vertices of $F$ (three faces and three edges meet at a vertex), and $3$-connectivity follows from that of $F$ because truncation of a triangulation preserves polyhedrality. (2) Each vertex lies on exactly one edge $(\varphi,e)(\varphi',e)$, and around a vertex of $F$ these edges alternate with face edges. (3) Write $A=P+C$ with $P$ the matching permutation and $C$ the adjacency of the disjoint face cycles; using the incidence of edges, faces and vertices of $F$, one constructs subspaces of dimension $N/2$ on which the quadratic form $x\mapsto x^{\mathsf T}Ax$ is nonpositive, respectively nonnegative, and Sylvester's law of inertia bounds the numbers of positive and of negative eigenvalues by $N/2$, which gives $\lambda_{N/2}\ge0\ge\lambda_{N/2+1}$; Manolopoulos, Woodall and Fowler refine the argument to show that the lowest unoccupied level is strictly antibonding, $\lambda_{N/2+1}<0$. The argument uses only that $L(F)$ is the leapfrog of a cubic polyhedron, which is why it covers non-fullerene cases such as the leapfrog of $K_4$, where the bound is attained with a zero eigenvalue.

## Sources

- P. W. Fowler and J. I. Steer, *The leapfrog principle: a rule for electron counts of carbon clusters*, Journal of the Chemical Society, Chemical Communications (1987), no. 18, p. 1403. <https://doi.org/10.1039/c39870001403>
- David E. Manolopoulos, Douglas R. Woodall and Patrick W. Fowler, *Electronic stability of fullerenes: eigenvalue theorems for leapfrog carbon clusters*, Journal of the Chemical Society, Faraday Transactions 88 (1992), no. 17, 2427–2435. <https://doi.org/10.1039/ft9928802427>
