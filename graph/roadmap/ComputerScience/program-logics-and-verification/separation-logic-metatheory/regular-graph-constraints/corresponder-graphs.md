# Corresponder graphs

A *corresponder graph* is a heap built from three chains, whose parameters record where the upper and the lower chain are cut into blocks.

Let $k \ge 2$, $n \ge 2$, and let

$$0 = u_0 < u_1 < \cdots < u_{k-1} < n, \qquad 0 = l_0 < l_1 < \cdots < l_{k-1} < n.$$

The corresponder graph $\mathrm{CG}(n, k, u_1, \ldots, u_{k-1}, l_1, \ldots, l_{k-1})$ is any [graph](pointer-graph.md) isomorphic to $G = \langle V, s_1, s_2, \mathsf{null}, \mathsf{root}\rangle$ with

$$V = \{\mathsf{null}, \mathsf{root}\} \cup \{C_0, \ldots, C_{2k-1}\} \cup \{U_0, \ldots, U_{2n-1}\} \cup \{L_0, \ldots, L_{2n-1}\},$$

a *corresponder* chain of $2k$ nodes and an *upper* and a *lower* chain of $2n$ nodes each, where $s_1$ runs along the three chains,

$$\begin{aligned}
s_1 = \ & \{\langle \mathsf{root}, C_0\rangle\} \cup \{\langle C_i, C_{i+1}\rangle : 0 \le i < 2k-1\} \cup \{\langle C_{2k-1}, \mathsf{null}\rangle\} \\
 &\cup\ \{\langle U_i, U_{i+1}\rangle : 0 \le i < 2n-1\} \cup \{\langle U_{2n-1}, \mathsf{null}\rangle\} \\
 &\cup\ \{\langle L_i, L_{i+1}\rangle : 0 \le i < 2n-1\} \cup \{\langle L_{2n-1}, \mathsf{null}\rangle\},
\end{aligned}$$

and $s_2$ ties the chains together,

$$\begin{aligned}
s_2 = \ & \{\langle \mathsf{root}, \mathsf{null}\rangle\} \cup \{\langle C_{2i}, U_{2u_i}\rangle : 0 \le i < k\} \cup \{\langle C_{2i+1}, L_{2l_i+1}\rangle : 0 \le i < k\} \\
 &\cup\ \{\langle U_{2i}, L_{2i}\rangle : 0 \le i < n\} \cup \{\langle L_{2i+1}, U_{2i+1}\rangle : 0 \le i < n\} \\
 &\cup\ \{\langle U_{2i+1}, \mathsf{root}\rangle : i \in \{l_0, \ldots, l_{k-1}\}\} \cup \{\langle U_{2i+1}, \mathsf{null}\rangle : i \in \{0, \ldots, n-1\} \setminus \{l_0, \ldots, l_{k-1}\}\} \\
 &\cup\ \{\langle L_{2i}, \mathsf{root}\rangle : i \in \{u_0, \ldots, u_{k-1}\}\} \cup \{\langle L_{2i}, \mathsf{null}\rangle : i \in \{0, \ldots, n-1\} \setminus \{u_0, \ldots, u_{k-1}\}\}.
\end{aligned}$$

Several families deserve notice. The edges $\langle U_{2i}, L_{2i}\rangle$ and $\langle L_{2i+1}, U_{2i+1}\rangle$ are present for *every* $i < n$: they align the two chains position by position and carry no parameter information. The parameters appear instead in the $\mathsf{root}$ or $\mathsf{null}$ marking of $U_{2i+1}$ and $L_{2i}$, and they cross over — the $l$-indices mark the *upper* chain and the $u$-indices the *lower* one. Finally $\mathsf{root}$ has the single $s_1$-edge to $C_0$, so the upper and lower chains are entered only through $s_2$, although $s_1$ runs along each of them once entered.

The graph is a [heap](is-heap.md). Both fields are total functions into $V$ once the two edges out of $\mathsf{null}$ are counted: every graph carries $\langle \mathsf{null}, \mathsf{null}\rangle$ in each field, and the source omits them from the display above, as it does throughout. Every node other than $\mathsf{null}$ is reachable from $\mathsf{root}$, through $\mathsf{root} \to C_0$ along the corresponder chain, then $C_{2i} \to U_{2u_i}$ with $u_0 = 0$ into the upper chain and $U_{2i} \to L_{2i}$ into the lower one.

Writing $u_k = l_k = n$, a convention this page adopts and which the source introduces only later, in the proof of its Claim 36 (where it is written with the index $n+1$ for $k$), the indices cut each of the two chains into $k$ blocks. Reading those blocks as the words of a correspondence instance is what lets a homomorphism out of a corresponder graph encode a solution; the index sequence itself is carried by the homomorphism's values on the $C$-nodes, not by the parameters.

Corresponder graphs are a subclass of the heaps, so a constraint satisfiable over corresponder graphs is satisfiable over heaps.

## Depends on

- [Graph](pointer-graph.md)
- [Heap](is-heap.md)
- [Homomorphism](is-hom.md)

## Proof depends on

None.

## Sources

- Viktor Kuncak and Martin Rinard, "Existential Heap Abstraction Entailment Is Undecidable", in *Static Analysis (SAS 2003)*, Lecture Notes in Computer Science 2694, Springer, 2003, pp. 418–438, <https://doi.org/10.1007/3-540-44898-5_24>; read in the authors' copy at <http://people.csail.mit.edu/rinard/paper/sas03.pdf>: Definition 15 (corresponder graphs) and Section 3.2.
- The earlier technical report, "Typestate Checking and Regular Graph Constraints", arXiv:cs/0408014v1, <https://arxiv.org/abs/cs/0408014v1>, Section 3.1, Definition 32, from which the edge sets above are transcribed, with Figure 3 showing the case $k = 2$, $n = 3$.
