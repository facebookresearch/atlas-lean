# Commutative and invertible operations give partial retroactivity for free

When the order of operations does not matter and every operation can be undone by another, a past change can be carried out at the present, so partial retroactivity costs nothing extra.

A set of operation types is **commutative** if the state resulting from any sequence of its operations is independent of their order, and **invertible** if every operation $u$ has an operation $u'$ such that performing $u$ then $u'$ leaves the state unchanged.

- If the operations are commutative, any data structure for them supports retroactive insertion of operations in the past, with queries about the present, at no additional asymptotic cost: performing the operation now gives the same present state.
- If the operations are commutative and invertible, any data structure for them can be made partially retroactive at no additional asymptotic cost: $\mathrm{Delete}(t)$ of an update $u$ is carried out by performing its inverse $u'$ at the present.
- Any data structure for a *searching problem*, maintaining a set $S$ under insertions and deletions with queries $Q(x, S)$, can be made partially retroactive at no additional asymptotic cost, provided every retroactive update keeps each object's operations an alternating sequence beginning with an insertion.

Examples: searchable dynamic partial sums over an array $A[1..N]$ (with $\mathrm{update}(i, c)$ inverted by $\mathrm{update}(i, -c)$), dictionaries, and dynamic convex hull or planar width structures.

These results give partial retroactivity only. Full retroactivity can be strictly harder: for maintaining a set of numbers under $\mathrm{insert}(c)$ with the query $\mathrm{sum}()$, partially retroactive updates take $O(1)$ time, yet answering queries about past times needs $\Omega(\log n)$ time in the cell-probe model, where $n$ is the maximum number of elements present at any time, by reduction from dynamic prefix sums. A priority queue is not covered either: $\mathrm{delete\text{-}min}()$ makes its operations non-commutative.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)
- [Replaying retroactive update histories](replaying-retroactive-update-histories.md)
- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)

## Proof depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 4.1, the definitions of commutative and invertible operation sets, Lemmas 1–3 and the partial-sums, dictionary and convex-hull examples; Section 3.2, Theorem 4 and its proof (partial vs full retroactivity for sums, reduction from dynamic prefix sums); Section 2.3 for $n$; Section 5.4 (non-commutativity of delete-min)
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
