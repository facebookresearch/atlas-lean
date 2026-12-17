# Alon–Yuster–Zwick triangle detection in O(m^{2ω/(ω+1)}) time

Alon, Yuster and Zwick split vertices by degree: triangles through a low-degree vertex are found by scanning paths of length two, and triangles among high-degree vertices by a matrix product. This finds a triangle in a graph with $m$ edges in $O(m^{2\omega/(\omega+1)})$ time, below $m^{1.41}$.

**Theorem (Alon, Yuster and Zwick, 1997).** Let $\alpha \in [2, 3]$ be a real number such that the product of two $N \times N$ matrices with integer entries can be computed with $O(N^{\alpha})$ arithmetic operations. Let $G = (V, E)$ be a finite graph, either undirected and simple or directed without loops or parallel arcs, with $m = |E| \ge 1$ edges, given as a list of its edges with vertices named $1, \dots, n$; assume there are no isolated vertices, so $n \le 2m$ (otherwise the bounds below hold with an additional $O(n)$ term for scanning the vertex set). A *triangle* of $G$ is a set of three pairwise adjacent vertices (in the directed case, a directed cycle $u \to v \to w \to u$). There is a deterministic algorithm that decides whether $G$ contains a triangle, and finds one if it does, in time

$$
O\big(m^{2\alpha/(\alpha+1)}\big),
$$

where integers of $O(\log m)$ bits are manipulated at unit cost. Since every real $\alpha$ greater than the matrix multiplication exponent $\omega$ is admissible, the time is $O(m^{2\omega/(\omega+1) + \varepsilon})$ for every $\varepsilon > 0$, and with the Coppersmith–Winograd bound $\omega \lt 2.376$ it is $O(m^{1.41})$. In the same paper, a cycle of length four in an undirected graph, if one exists, is found in time $O(m^{4/3})$.

## Expansion

Adjacency lists are built from the edge list in $O(m + n) = O(m)$ time. Fix a threshold $\Delta = m^{(\alpha-1)/(\alpha+1)}$ and call a vertex low if its degree is at most $\Delta$ and high otherwise. Triangles containing a low vertex are found deterministically with one boolean array of size $n$: for each vertex $u$, mark the (out-)neighbours of $u$ (respectively its in-neighbours, in the directed case, as appropriate for the orientation), then for each low neighbour $v$ of $u$ scan the neighbours $w$ of $v$ and test the mark of $w$, and finally unmark. The cost is $O(m)$ for marking plus $\sum_{v \text{ low}} \deg(v)^2 \le 2m\Delta$ for the scans. If no triangle is found, every triangle consists of high vertices; there are at most $2m/\Delta$ of them, their adjacency matrix $A_H$ is written down explicitly in $O((m/\Delta)^{2} + m)$ time, and a triangle among them is detected from $A_H^{2}$ (a triangle exists iff some position is nonzero in both $A_H^2$ and $A_H^{\top}$, respectively $A_H$ in the undirected case), at cost $O((m/\Delta)^{\alpha})$; a witness middle vertex is recovered from such a position in linear time. Balancing $m\Delta$ against $(m/\Delta)^{\alpha}$ gives $m^{2\alpha/(\alpha+1)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Handshake bound: the number of vertices of degree greater than $\Delta$ is at most $2m/\Delta$.
- Matrix characterization: $(A^2)_{uw}$ counts paths $u \to v \to w$, so $G$ has a triangle iff $(A^2)_{uw} \gt 0$ for some arc or edge $w \to u$.
- Definition of the matrix multiplication exponent $\omega$ as the infimum of achievable exponents.
- The marking-array method for deterministic adjacency tests along paths of length two through low-degree vertices.

## Depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)

## Proof depends on

- [Matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent.md)
- [Upper bounds on the matrix multiplication exponent](../../../TheoryOfComputation/algebraic-complexity/matrix-multiplication-exponent/matrix-multiplication-exponent-le-iff.md)

## Sources

- N. Alon, R. Yuster and U. Zwick, "Finding and counting given length cycles", Algorithmica 17(3) (1997), 209–223, [https://doi.org/10.1007/bf02523189](https://doi.org/10.1007/bf02523189) (Section 3: the theorem that a triangle in a directed or undirected graph can be found in $O(E^{2\omega/(\omega+1)}) = O(E^{1.41})$ time; the $O(E^{4/3})$ bound for undirected $C_4$ is stated in Section 1).
