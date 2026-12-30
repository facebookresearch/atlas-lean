# Step labelings for the Charles–Goren–Lauter walk

Fix distinct primes $p$ and $\ell$ with $p\equiv 1\pmod{12}$. Let $k=\overline{\mathbb{F}}_p$, let $V$ be the set of supersingular $j$-invariants over $k$, and choose a representative curve $E_j$ over $k$ with $j(E_j)=j$ for each $j\in V$. Fix a start vertex $j_0\in V$. For each $j\in V$, let $S_j$ be the set of order-$\ell$ subgroups of $E_j(k)$, viewed as outgoing edges of the supersingular $\ell$-isogeny graph. The $\ell$-torsion $E_j[\ell]$ in $E_j(k)$ is two-dimensional over $\mathbb{F}_\ell$, and $S_j$ is its set of lines, which has $\ell+1$ elements.

With $D=\{0,\ldots,\ell-1\}$, a **CGL step labeling** at $j_0$ consists of:

- an injection $\lambda_{\mathrm{start}}\colon D\to S_{j_0}$ for the first edge;
- for every $j\in V$ and every $B\in S_j$, a bijection $\lambda_{j,B}\colon D\to S_j\setminus\{B\}$ for continuation when the outgoing edge indexed by $B$ is excluded.

Here $B$ records the reverse edge, not merely the vertex from which the walk arrived. The first-edge labeling leaves exactly one outgoing edge at $j_0$ unused on the first step and is specified independently of the continuation labelings.

## Depends on

- [Supersingular l-isogeny graphs](supersingular-isogeny-graph.md)
- [Counting subgroups of prime-power order in the torsion of an elliptic curve](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/number-of-cyclic-subgroups-of-prime-power-torsion.md)

## Remarks

De Feo describes deterministic labels on the two continuations in a 3-regular graph. The maps above specify this rule in degree $\ell+1$, with a separate first-step convention. The cited version is an unrefereed arXiv version of the lecture notes.

## Sources

- Luca De Feo, [Mathematics of Isogeny Based Cryptography](https://arxiv.org/html/1711.04062v1) (2017), Section 1, Proposition 4; Section 11, Theorem 47(3); and Section 13, opening construction and Figure 10.
