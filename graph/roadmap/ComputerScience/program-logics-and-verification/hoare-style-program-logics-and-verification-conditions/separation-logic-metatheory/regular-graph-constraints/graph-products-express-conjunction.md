# Graph products express conjunction

Let $A$ and $B$ be finite pointer graphs. For $X=A,B$, write $V_X$ for its vertex set, $r_X$ for its root, $z_X$ for its null vertex, and $E_j^X$ for its edge relation of label $j\in\{1,2\}$. The product graph $A\times B$ has root $(r_A,r_B)$, null vertex $(z_A,z_B)$, and vertex set

$$
\{(r_A,r_B),(z_A,z_B)\}\ \cup\ \bigl((V_A\setminus\{r_A,z_A\})\times(V_B\setminus\{r_B,z_B\})\bigr).
$$

For vertices $(a,b)$ and $(a',b')$ in this set, the product has a label-$j$ edge from $(a,b)$ to $(a',b')$ exactly when $(a,a')\in E_j^A$ and $(b,b')\in E_j^B$.

**Lemma.** For every finite pointer graph $G$, not necessarily a heap,

$$
G\to A\times B\quad\Longleftrightarrow\quad (G\to A)\ \land\ (G\to B),
$$

where $X\to Y$ denotes the existence of a graph homomorphism from $X$ to $Y$.

## Proof sketch

Given homomorphisms $f:G\to A$ and $g:G\to B$, the map sending a vertex $x$ of $G$ to $(f(x),g(x))$ lands in the restricted vertex set: the root and null must map to their matching pairs, and every other vertex has two ordinary coordinates. The map preserves edges coordinatewise. Conversely, projecting a homomorphism into the product onto either coordinate preserves the labeled edges. The restriction on the vertex set ensures that neither projection sends an ordinary vertex to a distinguished one.

## Depends on

- [Graph](pointer-graph.md)
- [Satisfying a regular graph constraint](satisfies.md)

## Proof depends on

- [Homomorphism](is-hom.md) — the edge and distinguished-vertex conditions are preserved by pairing and projection.

## Remarks

The cited version is an unrefereed technical report.

## Sources

- Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1). Section 2.9.1, Definition 24 and Proposition 25, pp. 6–7.
