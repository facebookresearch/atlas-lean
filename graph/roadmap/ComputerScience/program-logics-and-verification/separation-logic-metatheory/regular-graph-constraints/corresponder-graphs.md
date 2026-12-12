# Corresponder graphs

A *corresponder graph* is a heap built from three chains whose parameters record a candidate solution of a Post correspondence problem instance.

Fix $k \ge 2$ and $n \ge 2$, and indices $0 = u_0 < u_1 < \cdots < u_{k-1} < u_k = n$ and $0 = l_0 < l_1 < \cdots < l_{k-1} < l_k = n$. The corresponder graph

$$\mathrm{CG}(n, k, u_1, \ldots, u_{k-1}, l_1, \ldots, l_{k-1})$$

is the [graph](pointer-graph.md) $G = \langle V, s_1, s_2, \mathsf{null}, \mathsf{root}\rangle$, up to isomorphism, whose vertices are

$$V = \{\mathsf{null}, \mathsf{root}\} \cup \{C_0, \ldots, C_{2k-1}\} \cup \{U_0, \ldots, U_{2n-1}\} \cup \{L_0, \ldots, L_{2n-1}\},$$

so it carries a *corresponder* chain of $2k$ nodes and an *upper* and a *lower* chain of $2n$ nodes each. The field $s_1$ runs along the chains, starting from $\mathsf{root}$ at $C_0$, and the field $s_2$ carries the further edges that tie the chains together at the positions the parameters $u_i$ and $l_i$ name; both fields are total functions into $V$, which is what makes the graph a [heap](is-heap.md).

The two sequences of indices mark where the upper and the lower chain are cut into $k$ blocks. Reading those blocks as the words of a correspondence instance is what lets a homomorphism from a corresponder graph into a constraint graph encode a solution, and that is the whole purpose of the family.

Corresponder graphs are a subclass of the heaps, so a constraint satisfiable over corresponder graphs is satisfiable over heaps.

## Depends on

- [Graph](pointer-graph.md)
- [Heap](is-heap.md)
- [Homomorphism](is-hom.md)

## Proof depends on

None.

## Sources

- Viktor Kuncak and Martin Rinard, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, Section 3.1, Definition 32 and Figure 3 (an example with $k = 2$, $n = 3$). The refereed version is "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>.
