# Booth–Lueker PQ-trees: consecutive ones and interval graphs in linear time

PQ-trees represent all orderings of a ground set in which every member of a given family of subsets appears consecutively. Booth and Lueker update them in linear total time, which decides the consecutive-ones property of a 0/1 matrix and recognizes interval graphs in time linear in the input size.

**Theorem (Booth and Lueker, 1976).** *(Consecutive ones.)* Let $U$ be a finite set with $n = |U|$ elements and let $\mathcal{F} = (S_1, \dots, S_m)$ be a finite family of subsets of $U$, of total size $f = \sum_{i=1}^{m} |S_i|$; the family is given in sparse form, as $m$ lists of the elements of $S_1, \dots, S_m$ (equivalently, an $m \times n$ $0/1$ matrix given by the column positions of its $f$ ones in each row; a dense matrix would already take $\Theta(mn)$ time to read). The family has the *consecutive-ones property* if there is a linear order of $U$ in which every $S_i$ is a set of consecutive elements (equivalently, the columns of the matrix can be permuted so that the ones of every row are contiguous). There is a deterministic algorithm that decides whether $\mathcal{F}$ has the consecutive-ones property (for $n = 0$ the answer is yes, witnessed by the empty order and the empty tree) in time

$$
O(n + m + f)
$$

on a random-access machine; when the property holds it outputs a PQ-tree whose frontiers are exactly the admissible linear orders of $U$, and in particular one such order.

*(Interval graphs.)* A finite simple graph $G = (V, E)$ is an *interval graph* if there are closed intervals $I_v \subseteq \mathbb{R}$, $v \in V$, such that for distinct $u, v$ we have $uv \in E$ if and only if $I_u \cap I_v \ne \emptyset$. There is a deterministic algorithm that, given $G$ by adjacency lists, decides in time $O(|V| + |E|)$ whether $G$ is an interval graph.

## Expansion

A PQ-tree over $U$ is an ordered rooted tree whose leaves are the elements of $U$ and whose internal nodes are P-nodes (children may be permuted arbitrarily) or Q-nodes (children may only be reversed); its frontiers form a set of orders of $U$. The algorithm starts from the universal tree (one P-node over all leaves) and processes the sets one at a time with the REDUCE operation, which restricts the represented orders to those in which the current set is consecutive by applying a finite list of local templates bottom-up from the pertinent leaves. The heart of the proof is that each template application preserves exactly the admissible orders, and an amortized analysis charging template work to the elements of the current set and to a potential on the tree, so that reductions for all sets cost $O(n + m + f)$ in total.

For interval graphs one uses the Fulkerson–Gross characterization: $G$ is an interval graph if and only if $G$ is chordal and its maximal cliques can be linearly ordered so that the cliques containing each vertex are consecutive. Chordality and the at most $|V|$ maximal cliques, of total size $O(|V| + |E|)$, are obtained in linear time from a perfect elimination order computed by lexicographic breadth-first search; the consecutive-ones test is then applied to the vertex-by-clique incidence family.

Key unstated prerequisites needed before this node is ready for formalization:

- PQ-trees and their equivalence relation (permuting children of P-nodes, reversing children of Q-nodes), with the frontier set of a tree.
- Correctness of the REDUCE templates: after reducing by $S$, the frontiers are exactly the previous frontiers in which $S$ is consecutive, or the tree becomes the null tree when there are none.
- The amortized linear-time bound for a sequence of reductions, including the bookkeeping that avoids parent pointers inside Q-nodes.
- Fulkerson–Gross theorem: a graph is an interval graph if and only if it is chordal and its maximal-clique incidence has the consecutive-ones property.
- Linear-time recognition of chordal graphs and listing of their maximal cliques from a perfect elimination order.

## Depends on

None.

## Proof depends on

- [Perfect elimination orders and chordal graphs](../../programming-language-semantics/register-allocation/perfect-elimination-orders-and-chordal-graphs.md)
- [Rose–Tarjan–Lueker lexicographic BFS recognizes chordal graphs](rose-tarjan-lueker-lexbfs-chordal.md)

## Sources

- K. S. Booth and G. S. Lueker, "Testing for the consecutive ones property, interval graphs, and graph planarity using PQ-tree algorithms", Journal of Computer and System Sciences 13(3) (1976), 335–379, [https://doi.org/10.1016/s0022-0000(76)80045-1](https://doi.org/10.1016/s0022-0000(76)80045-1) (main theorems on the consecutive-ones property in time $O(n + m + f)$ for sparse input and on linear-time interval graph recognition, stated in Section 1; the PQ-tree templates and their analysis in the body).
