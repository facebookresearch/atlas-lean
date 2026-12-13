# Grünbaum–Motzkin existence theorem for fullerenes

Every fullerene has exactly twelve pentagonal faces, and a fullerene with exactly $h$ hexagonal faces exists if and only if $h\ge0$ and $h\ne1$; equivalently, a fullerene with $n$ vertices exists exactly for even $n\ge20$ with $n\ne22$.

Use fullerenes $F$ with $n$ vertices and $f_5$ pentagonal and $f_6$ hexagonal faces as in [Fullerene graph](fullerene-graph.md), and write $h=f_6$.

**Theorem.**

1. Every fullerene satisfies $f_5=12$, $n=20+2h$ and $\lvert E(F)\rvert=30+3h$.
2. For an integer $h\ge0$ there is a fullerene with exactly $h$ hexagonal faces if and only if $h\ne1$.

Hence the possible vertex counts are $n=20$ and all even $n\ge24$. The case $h=0$ is the dodecahedron, $h=2$ is the $24$-vertex cage with two antipodal hexagons each surrounded by six pentagons, and the buckminsterfullerene graph has $h=20$, $n=60$.

## Context

Undergraduate-to-graduate combinatorics of polytopes with a chemical application: fullerenes model the all-carbon cages $\mathrm C_n$, and the theorem fixes exactly which cage sizes can occur. Grünbaum and Motzkin obtained it in a study of polyhedra with pentagonal and hexagonal faces, decades before carbon cages were discovered.

## Depends on

- [Fullerene graph](fullerene-graph.md)

## Proof depends on

- [Euler's formula for connected plane multigraphs](../../../Geometry/discrete-geometry/open-problems-project/incidences-and-drawings/murty-s-magic-configurations/weighted-great-circle-arrangements/euler-formula-for-plane-multigraphs.md)

## Proof sketch

(1) With $V=n$, $E=3n/2$ and $F=f_5+f_6$, Euler's formula $V-E+F=2$ and the face-degree count $5f_5+6f_6=2E$ give $f_5=12$, and then $n=(5\cdot12+6h)/3=20+2h$. (2) Nonexistence for $h=1$: the six faces around the unique hexagon are distinct pentagons forming a ring, whose outer boundary is a $12$-cycle alternating between vertices already of degree $3$ and vertices needing one more edge; the complementary disk must be tiled by the remaining six pentagons, Euler counting forces exactly four interior vertices there, while each of those six pentagons must contain one boundary path of length $2$ and two further vertices, which a short case analysis shows must be six distinct interior vertices, a contradiction. Existence for $h\ge2$: Grünbaum and Motzkin give explicit constructions, for example gluing two caps along matching boundary patterns and inserting belts of hexagons, together with finitely many small cases.

## Sources

- B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751. <https://doi.org/10.4153/cjm-1963-071-3>
