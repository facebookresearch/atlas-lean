# Gordon–Davison transfer-matrix theorem for catacondensed benzenoids

The Kekulé count of an unbranched catacondensed benzenoid chain is a product of $2\times2$ transfer matrices, one per internal hexagon, chosen by whether that hexagon is linearly or angularly annelated; hence $h+1\le K\le F_{h+2}$.

Use the definitions of benzenoid system, Kekulé structure and $K(B)$ from the [John–Sachs determinant theorem](john-sachs-determinant-theorem-for-benzenoids.md). A benzenoid system $B$ with $h\ge1$ hexagons is *catacondensed* if it has no internal vertex (every vertex lies on the perimeter), and *unbranched* if its hexagons can be numbered $H_1,\dots,H_h$ so that $H_i$ and $H_j$ share an edge exactly when $\lvert i-j\rvert=1$. For $1\le i\le h-1$ let $e_i$ be the edge shared by $H_i$ and $H_{i+1}$. For $2\le i\le h-1$ the edges $e_{i-1}$ and $e_i$ of $H_i$ are disjoint; $H_i$ is *linearly annelated* (L) if they are opposite edges of $H_i$ and *angularly annelated* (A) otherwise. Put

$$\mathsf L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad \mathsf A=\begin{pmatrix}1&1\\1&0\end{pmatrix},$$

and let $M_i$ be $\mathsf L$ or $\mathsf A$ according to the type of $H_i$.

**Theorem.** If $h=1$ then $K(B)=2$. If $h\ge2$ then

$$K(B)=\begin{pmatrix}1&1\end{pmatrix}M_{h-1}M_{h-2}\cdots M_2\begin{pmatrix}2\\1\end{pmatrix},$$

the empty product being the identity when $h=2$. In particular $K(B)$ depends only on the word in $\mathsf L,\mathsf A$, not on the side to which each angular hexagon turns, and with Fibonacci numbers $F_1=F_2=1$,

$$h+1\le K(B)\le F_{h+2},$$

with equality on the left exactly when every internal hexagon is linear (the acenes) and on the right exactly when every internal hexagon is angular (the fibonacenes). Thus every unbranched catacondensed benzenoid has a Kekulé structure.

## Context

Graduate mathematical chemistry. The recursion behind the matrices goes back to Gordon and Davison's resonance topology of fully aromatic hydrocarbons; the extremal bounds single out anthracene-type and phenanthrene-type chains (naphthalene $3$, anthracene $4$, phenanthrene $5$).

## Depends on

- [John–Sachs determinant theorem for Kekulé counts of benzenoids](john-sachs-determinant-theorem-for-benzenoids.md)

## Proof depends on

None.

## Expansion

Let $B_i=H_1\cup\dots\cup H_i$, $K_i=K(B_i)$, and $D_i$ the number of perfect matchings of $B_i$ minus the two ends of $e_i$. The hexagon $H_{i+1}$ adds a path $u\,a\,b\,c\,d\,v$ with $e_i=uv$ and four new degree-two vertices, so a perfect matching of $B_{i+1}$ either contains $ab,cd$ (giving $K_i$ choices) or contains $ua,bc,dv$ (giving $D_i$ choices): $K_{i+1}=K_i+D_i$. If $H_i$ is linear, deleting the ends of $e_i$ forces the two remaining degree-two vertices of $H_i$ onto the ends of $e_{i-1}$, so $D_i=D_{i-1}$; if angular, one forced edge leaves both ends of $e_{i-1}$ free and $D_i=K_{i-1}$. With $K_1=2$, $D_1=1$ this is the matrix product. Since $D_i\ge1$ the sequence $K_i$ strictly increases, giving $K_i\ge K_{i-1}+1$, and $D_i\le K_{i-1}$ gives $K_i\le K_{i-1}+K_{i-2}$ with $K_0:=1$; the equality cases follow from strictness. Missing prerequisites on the graph: catacondensed and unbranched benzenoid chains with their annelation word, and the edge-deletion recursion for perfect matchings.

## Sources

- M. Gordon and W. H. T. Davison, *Theory of Resonance Topology of Fully Aromatic Hydrocarbons. I*, The Journal of Chemical Physics 20 (1952), no. 3, 428–435. <https://doi.org/10.1063/1.1700437>
- S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry, Springer, 1988. <https://doi.org/10.1007/978-3-662-00892-8>
