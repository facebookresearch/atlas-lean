# Corresponder graphs

A **corresponder graph** is a pointer graph isomorphic to a graph of the following form, where the isomorphism preserves the two edge labels and the distinguished root and null vertices. Choose integers $k,n\ge 2$ and two sequences of integers

$$
0=u_0<u_1<\cdots<u_{k-1}<n,\qquad 0=l_0<l_1<\cdots<l_{k-1}<n.
$$

The graph $\operatorname{CG}(n,k,u_1,\ldots,u_{k-1},l_1,\ldots,l_{k-1})$ has distinct vertices $\mathrm{root}$, $\mathrm{null}$, $C_0,\ldots,C_{2k-1}$, $U_0,\ldots,U_{2n-1}$, and $L_0,\ldots,L_{2n-1}$. Write $s_1(x)$ and $s_2(x)$ for the unique successors of vertex $x$ under labels $1$ and $2$.

The $s_1$ edges between non-null vertices form the three chains $\mathrm{root},C_0,\ldots,C_{2k-1}$, $U_0,\ldots,U_{2n-1}$, and $L_0,\ldots,L_{2n-1}$, directed in the displayed order. The last vertex of each chain has $s_1$-successor $\mathrm{null}$, and $s_1(\mathrm{null})=\mathrm{null}$.

For label $2$, both $\mathrm{root}$ and $\mathrm{null}$ have successor $\mathrm{null}$. For $0\le i<k$ set

$$
s_2(C_{2i})=U_{2u_i},\qquad s_2(C_{2i+1})=L_{2l_i+1}.
$$

For $0\le j<n$ set

$$
s_2(U_{2j})=L_{2j},\qquad s_2(L_{2j+1})=U_{2j+1}.
$$

For the same range of $j$, the successor $s_2(U_{2j+1})$ is $\mathrm{root}$ if $j$ is one of $l_0,\ldots,l_{k-1}$ and $\mathrm{null}$ otherwise. The successor $s_2(L_{2j})$ is $\mathrm{root}$ if $j$ is one of $u_0,\ldots,u_{k-1}$ and $\mathrm{null}$ otherwise. There are no other edges.

This graph is a heap: the two successor functions are total, the root reaches the start of the $C$-chain, and $C_0$ reaches $U_0$, which reaches $L_0$.

## Depends on

- [Graph](pointer-graph.md)
- [Heap](is-heap.md)

## Remarks

The cited version is an unrefereed technical report.

## Sources

- Viktor Kuncak and Martin Rinard, *Typestate Checking and Regular Graph Constraints*, MIT-LCS-TR-863, 2002, [arXiv version 1](https://arxiv.org/pdf/cs/0408014v1). Section 3.1, Definition 32, p. 8; Figure 3, p. 9.
