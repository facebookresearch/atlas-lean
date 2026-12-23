# Time bounds for path minima in the Lengauer–Tarjan algorithm

For a flowgraph with $n\ge 2$ vertices and $m$ edges, consider the [sequence of forest operations](lengauer-tarjan-operation-count.md) in the decreasing-number pass. The following bounds cover all $n-1$ links and up to $m+n-1$ evaluations **together**, including the work of maintaining the path minima:

- With direct parent links and path compression during evaluation, the total time is $O(m\log n)$.
- With path compression on auxiliary trees kept balanced by subtree size during linking, the total time is $O(m\,\alpha(m,n))$.

Here $m$ counts edges, not queries. The inverse used in the second bound is

$$
\alpha(m,n)=\min\{i\ge 1:A(i,\lfloor 2m/n\rfloor)>\log_2 n\}.
$$

For nonnegative integers $i,j$ the function $A$ is given by

$$
A(i,j)=\begin{cases}
0 & j=0,\\
2^j & i=0,\ j\ge 1,\\
A(i-1,2) & i\ge 1,\ j=1,\\
A(i-1,A(i,j-1)) & i\ge 1,\ j\ge 2.
\end{cases}
$$

## Depends on

- [LINK and EVAL for tree-path minima](link-and-eval-for-tree-path-minima.md)
- [Counting LINK and EVAL calls in the Lengauer–Tarjan algorithm](lengauer-tarjan-operation-count.md)

## Expansion

- For direct links, state how the minimum over the representatives on a compressed ancestor chain relates to the minimum on the original forest path, and bound the total number of pointer traversals.
- For balanced links, state the representation and size invariants of the auxiliary trees and bound the combined cost of restructuring them during links and compressing paths during evaluations.

## Sources

- T. Lengauer and R. E. Tarjan, [*A Fast Algorithm for Finding Dominators in a Flowgraph*](https://www.cs.princeton.edu/courses/archive/spr03/cs423/download/dominators.pdf), *ACM Transactions on Programming Languages and Systems* 1(1):121–141, 1979, §1, p. 123 (normalization of $A$ and $\alpha$), §4, pp. 129, 131–132 (path-minimum invariant (3), the two implementations and their total time bounds; the authors cite their reference 14 rather than give the full analysis).
