# Edelsbrunner–Guibas topological sweep of a line arrangement

A simple arrangement of n lines can be swept by a topological line that passes the vertices one at a time in an order compatible with every line, using quadratic time and only linear working space.

**Theorem (Edelsbrunner and Guibas, 1989).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost). Let $H$ be a set of $n \ge 2$ lines in the plane, no two parallel and no three through a common point, in a coordinate system in which no line of $H$ is vertical. Then $\mathcal{A}(H)$ has exactly $\binom{n}{2}$ vertices, and on each line the $x$-coordinate orders its vertices from left to right. A *cut* is a sequence $(c_1, \dots, c_n)$ of edges of $\mathcal{A}(H)$, one on each line, such that for $1 \le i < n$ the edges $c_i$ and $c_{i+1}$ lie on the boundary of a common face, with $c_i$ above and $c_{i+1}$ below that face. The *leftmost cut* consists of the left unbounded edges. An *elementary step* applies to two consecutive cut edges $c_i, c_{i+1}$ with a common right endpoint $v$: it replaces them by the edges following $v$ on their lines, which swaps their order. Starting from the leftmost cut, every maximal sequence of elementary steps has length exactly $\binom{n}{2}$ and passes each vertex once. The order in which the vertices are passed is a linear extension of the partial order in which $u$ precedes $v$ whenever $u$ and $v$ lie on a common line and $u$ is left of $v$. There is an algorithm that performs such a sequence, reporting each vertex when it is passed, in $O(n^2)$ time using $O(n)$ working space (not counting the output).

Each cut is the sequence of edges crossed by a curve that meets every line exactly once and passes through no vertex. Without the no-parallel hypothesis the vertex count $\binom{n}{2}$ fails, and without a non-vertical coordinate system the left-to-right order on a line is undefined.

## Expansion

A step is always possible until the rightmost cut is reached: the leftmost right endpoint among the cut edges is the common right endpoint of two consecutive cut edges. Each step passes one new vertex, so there are exactly $\binom{n}{2}$ steps. The algorithm maintains the cut, a stack of *ready* pairs (consecutive cut edges with a common right endpoint) and two *horizon trees*: the upper tree records, for each cut edge, the first line met when walking right along it from the cut, from above; the lower tree does the same from below. Right endpoints of cut edges are read off the horizon trees, which detects ready pairs in constant time. After a step, only the trees near the two swapped lines change, and they are repaired by walking along the bays of the trees. An amortization argument bounds the total length of these walks by $O(n^2)$, which replaces the $O(\log n)$ priority queue of the Bentley–Ottmann sweep. Only the cut, the stack and the two trees are stored, for $O(n)$ space.

Key unstated prerequisites needed before this node is ready for formalization:

- Simple line arrangements, their vertex count, and the left-to-right order of the vertices on each line
- Cuts and elementary steps, and the existence of a step at every non-final cut
- Upper and lower horizon trees and the amortized bound on the total cost of their updates
- The Bentley–Ottmann sweep as the baseline with an $O(\log n)$ factor

## Depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [Complexity of a simple line arrangement](../../arrangements-and-duality/complexity-of-a-simple-line-arrangement.md)

## Proof depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [Complexity of a simple line arrangement](../../arrangements-and-duality/complexity-of-a-simple-line-arrangement.md)
- [Incremental construction of a line arrangement](../../arrangements-and-duality/incremental-construction-of-a-line-arrangement.md)
- [Bentley–Ottmann plane sweep](../../line-segment-intersection-reporting/bentley-ottmann-plane-sweep.md)

## Sources

- H. Edelsbrunner and L. J. Guibas, "Topologically sweeping an arrangement", *Journal of Computer and System Sciences* 38(1) (1989), 165–194, [https://doi.org/10.1016/0022-0000(89)90038-x](https://doi.org/10.1016/0022-0000%2889%2990038-x) (main theorem).
