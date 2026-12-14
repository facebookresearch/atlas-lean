# Chazelle: pointer-machine lower bound for orthogonal range reporting

Chazelle proved that on a pointer machine, any structure reporting the $k$ points of a $d$-dimensional orthogonal query range in polylogarithmic plus $O(k)$ time needs space of order $n(\log n/\log\log n)^{d-1}$.

**Theorem (Chazelle, 1990).** Fix $d \ge 2$ and $c > 0$. Any pointer-machine data structure that stores $n$ points in $\mathbb{R}^d$ and reports, for every axis-parallel box $Q$, the $k$ points of the set in $Q$ in time $O(\log^c n + k)$ must use

$$
\Omega\Bigl(n \Bigl(\frac{\log n}{\log \log n}\Bigr)^{d-1}\Bigr)
$$

storage cells (nodes), for some point sets of every size $n \ge 4$. For $d = 2$ this matches his upper bound of $O(n \log n / \log\log n)$ space with $O(\log n + k)$ query time.

## Expansion

In the pointer-machine model a query must visit a node for every reported point, and each node stores a constant amount of data, so many query ranges with large outputs force the structure to store points repeatedly. Chazelle constructs a point set with a hierarchical grid structure and a family of query boxes such that each box contains many points while any two boxes share few points; a counting argument over the nodes reachable within the time bound then forces the stated total storage.

Key unstated prerequisites needed before this node is ready for formalization:

- The pointer machine model and query algorithms that must touch each reported item.
- Orthogonal range reporting with range trees as the matching upper-bound framework.
- Combinatorial constructions of point sets with many large, nearly disjoint query ranges.

## Depends on

- [Pointer machine](../b-trees-skip-lists-and-adaptive-trees/pointer-machine-search-trees/pointer-machine.md)
- [Chazelle: a functional approach to orthogonal range searching](chazelle-functional-range-searching.md)

## Proof depends on

- [Pointer machine](../b-trees-skip-lists-and-adaptive-trees/pointer-machine-search-trees/pointer-machine.md)

## Sources

- B. Chazelle, “Lower bounds for orthogonal range searching: I. The reporting case”, *Journal of the ACM* 37(2) (1990), 200–212, [doi:10.1145/77600.77614](https://doi.org/10.1145/77600.77614) (main theorem, stated in Section 1).
