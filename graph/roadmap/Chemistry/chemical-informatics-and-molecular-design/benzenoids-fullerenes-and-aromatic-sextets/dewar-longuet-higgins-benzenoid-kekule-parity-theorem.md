# Dewar–Longuet-Higgins Kekulé parity theorem for benzenoids

In a benzenoid system every cycle alternating with respect to a Kekulé structure has length $\equiv2\pmod4$, so all Kekulé structures have the same parity. The adjacency determinant is $\det A=(-1)^{n/2}K^2$ when the number $n$ of vertices is even, and $0$ when $n$ is odd.

Use benzenoid systems $B$, hexagons, internal vertices, Kekulé structures, $M$-alternating cycles and $K(B)$ as in [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md). Let $B$ have $n$ vertices, $h$ hexagons and $n_i$ internal vertices, and let $A$ be its adjacency matrix, the [Hückel matrix](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md) with $\alpha=0$, $\beta=1$. For a cycle $Z$ of $B$ write $h(Z)$ and $n_i(Z)$ for the numbers of hexagons and of vertices of $B$ strictly inside $Z$.

**Theorem.**

1. $n=4h+2-n_i$, and every cycle $Z$ of $B$ has length $\lvert Z\rvert=4h(Z)+2-2n_i(Z)$.
2. If $M$ is a Kekulé structure and $Z$ is $M$-alternating, then $n_i(Z)$ is even and $\lvert Z\rvert\equiv2\pmod4$.
3. If $M_1,M_2$ are Kekulé structures, $M_1\triangle M_2$ is a disjoint union of cycles each of length $\equiv2\pmod 4$; consequently, after numbering the two colour classes, all Kekulé structures, read as bijections from black to white vertices, are permutations of the same sign.
4. $n$ is even or $K(B)=0$, and

$$\det A=(-1)^{n/2}K(B)^2\quad(n\text{ even}),\qquad \det A=0\quad(n\text{ odd}).$$

In particular $0$ is a Hückel eigenvalue of $B$ exactly when $B$ has no Kekulé structure.

## Context

Graduate mathematical chemistry. Benzenoids contain no conjugated circuits of size $4m$, the graph-theoretic form of Hückel's $4m+2$ rule; Dewar and Longuet-Higgins related the determinant of the adjacency matrix of an alternant hydrocarbon to its Kekulé structures counted with signs, and Cyvin and Gutman present the parity of alternating cycles and the resulting equality of the algebraic structure count $\lvert\det A\rvert^{1/2}$ with $K(B)$ for benzenoids.

## Depends on

- [Benzenoid system and Kekulé structures](benzenoid-system-and-kekule-structures.md)
- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Euler's formula for connected plane multigraphs](../../../Geometry/discrete-geometry/open-problems-project/incidences-and-drawings/murty-s-magic-configurations/weighted-great-circle-arrangements/euler-formula-for-plane-multigraphs.md)

## Proof sketch

(1) Euler's formula for the plane graph $B$ with $h+1$ faces, together with degree counting (internal vertices have degree $3$, perimeter vertices degree $2$ or $3$), gives $n=4h+2-n_i$; applying it to the benzenoid system bounded by $Z$ and subtracting its internal vertices gives the cycle length. (2) Vertices of $Z$ are matched along $Z$, so by the Jordan curve theorem the interior vertices are matched among themselves and $n_i(Z)$ is even. (3) The symmetric difference of two perfect matchings consists of alternating cycles, and a cycle of length $2m$ composes the two bijections by a cyclic permutation of sign $(-1)^{m-1}$, which is $+1$ when $2m\equiv2\pmod4$. (4) Expand $\det A$ over permutations: only those whose cycles are transpositions of adjacent vertices or traversals of cycles of $B$ contribute, so $\det A=\sum_S(-1)^{c(S)+r(S)}2^{r(S)}$ over spanning subgraphs $S$ consisting of $c(S)$ disjoint edges and $r(S)$ disjoint cycles $Z_1,\dots,Z_r$ (each even cycle has two traversals of sign $-1$). Such an $S$ yields a Kekulé structure for which every $Z_j$ is alternating, so by (2) each $\lvert Z_j\rvert/2$ is odd and $c(S)+r(S)\equiv c(S)+\sum_j\lvert Z_j\rvert/2=n/2\pmod2$. Finally $\sum_S2^{r(S)}=K^2$, because ordered pairs $(M_1,M_2)$ of Kekulé structures correspond to such $S$ with each cycle split in two ways.

## Sources

- M. J. S. Dewar and H. C. Longuet-Higgins, *The correspondence between the resonance and molecular orbital theories*, Proceedings of the Royal Society of London. Series A 214 (1952), no. 1119, 482–493. <https://doi.org/10.1098/rspa.1952.0184>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, vol. 46, Springer, 1988, Ch. 3 (*Kekulé Structures and their Numbers: General Results*, pp. 24–32) and Ch. 14 (*Determinant Formulas*, pp. 245–272). <https://doi.org/10.1007/978-3-662-00892-8>
