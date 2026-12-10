# Non-binary stack-free orchards: μ* encoding fails

This page asks a question about the modified μ-representation. This is the multiset that holds, for each node, its in-degree followed by its path counts to the leaves. Does it still determine a stack-free orchard network up to isomorphism when tree-nodes may have out-degree greater than 2?

**Setting.** A *phylogenetic network* on a finite leaf set $X$ is a rooted directed acyclic graph without parallel arcs or elementary (in-degree $1$, out-degree $1$) nodes, whose leaves are bijectively labeled by $X$, whose reticulations (in-degree $\ge2$) have out-degree $1$, and whose root has out-degree $\ge2$ unless $|X|=1$. A *tree-node* is a node of in-degree at most $1$. The out-degree $\delta^+(v)$ of a node $v$ is the number of arcs that start in $v$, the in-degree $\delta^-(v)$ is the number of arcs that end in $v$, and the *degree* of $v$ is $\delta^-(v)+\delta^+(v)$. A network is *non-binary* when tree-nodes other than the root may have out-degree greater than $2$, so that it need not be semi-binary. It is *stack-free* if no reticulation is the child of a reticulation, and *orchard* if it can be reduced to a single leaf by repeatedly reducing cherries $(a,b)$ (two leaves with a common parent; delete $b$) and reticulated cherries $(a,b)$ (the parent $p_b$ of $b$ is a reticulation whose parent is the parent $p_a$ of $a$; delete the arc $p_ap_b$), suppressing elementary nodes after each step. Two networks $N_1,N_2$ on $X$ are *isomorphic*, written $N_1\cong N_2$, if some bijection between their node sets maps arcs to arcs and keeps the leaf labels.

For a node $v$, the **μ-vector** $\mu(v)\in\mathbb{Z}_{\ge0}^X$ has $a$-coordinate equal to the number of directed paths from $v$ to leaf $a$. Let $\oplus$ denote the concatenation of vectors. The **modified μ-vector** prepends the in-degree, $\mu^\ast(v)=\delta^-(v)\oplus\mu(v)\in\mathbb{Z}^{1+|X|}$, and $\mu^\ast(N)$ is the multiset $\{\mu^\ast(v):v\in V(N)\}$ of modified μ-vectors, where $V(N)$ is the node set of $N$. A class of networks is *encoded* by the modified μ-representation if any two networks $N_1,N_2$ in it with $\mu^\ast(N_1)=\mu^\ast(N_2)$ satisfy $N_1\cong N_2$. Corresponding nodes are nodes that the equality of the two $\mu^\ast$-representations matches, that is, nodes with the same modified μ-vector.

**Theorem.** Non-binary stack-free orchard networks are *not* encoded by their modified μ-representation: there exist two non-isomorphic stack-free orchard networks with equal $\mu^\ast$-representations (and equal out-degrees at corresponding nodes), with a tree-node of out-degree $3$ as the only node of degree greater than $3$.

## Depends on

- [Orchard networks and cherry picking](../../../orchard-phylogenetic-networks/orchard-networks-and-cherry-picking.md)

## Proof depends on

- [Orchard networks and cherry picking](../../../orchard-phylogenetic-networks/orchard-networks-and-cherry-picking.md)

## Expansion

Leaves have unit μ-vectors and every internal node's μ-vector is the sum of its children's. In the non-binary case, a node of out-degree $3$ can have its μ-vector written as two different sums of children's vectors. So reticulated cherries are no longer determined.

## Sources

- Christopher Reichling, Leo van Iersel and Yukihiro Murakami, "Metrics for classes of semi-binary phylogenetic networks using μ-representations", Advances in Applied Mathematics 172 (2026), 102953, <https://doi.org/10.1016/j.aam.2025.102953>; numbering as in arXiv:2412.05107: Theorem 2 (Section 3.4).
- G. Cardona, F. Rosselló, G. Valiente, "Comparison of tree-child phylogenetic networks", IEEE/ACM Transactions on Computational Biology and Bioinformatics 6 (2009) 552–569, <https://doi.org/10.1109/TCBB.2007.70270> (μ-representation encodes tree-child networks).
