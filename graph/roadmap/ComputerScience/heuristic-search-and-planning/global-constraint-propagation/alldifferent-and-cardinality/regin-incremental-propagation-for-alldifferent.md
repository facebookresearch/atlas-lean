# Régin's incremental propagation for ALLDIFFERENT

Let $G$ be the [value graph](alldifferent-constraint.md) of a constraint $\mathrm{ALLDIFFERENT}(X_C)$, with value set $Y$ the
union of the initial domains and $m$ the initial number of edges, and let $G$ and $M$ be the output of [Régin's GAC
filtering](regin-filtering-of-alldifferent-from-a-covering-matching.md), from its initial run or from the previous step 3 below:
$M$ is a matching covering $X_C$ and the vital edges of $M$, those that belong to every maximum matching, are marked as in
item 3 of that page. $G$ is held in doubly linked adjacency lists with cross pointers between the two copies of each edge, so
that removing an edge from $G$, and from $M$, costs $O(1)$. The propagation step $\textsf{DIFF-PROPAGATION}(G, M, \mathit{ER})$, following Régin's Algorithm 3 with its step 2 done by one augmenting-path search per lost matching edge,
receives a nonempty set $\mathit{ER}$ of $k$ edges to remove (values deleted from domains for other reasons) and:

1. removes the edges of $\mathit{ER}$ from $G$ and from $M$, and fails if one of them is marked vital, that is, was vital in
   $G$ before the removal;
2. if a matching edge was removed, extends the remaining matching, of cardinality at least $|M| - k$, by augmenting paths to a
   matching covering $X_C$, with at most one augmenting-path search from each variable whose matching edge was removed, and
   fails as soon as such a search finds no free value;
3. removes from $G$, by [Régin's GAC filtering](regin-filtering-of-alldifferent-from-a-covering-matching.md), every edge that
   belongs to no matching covering $X_C$, marks the vital edges, and returns the removed edges.

The value graph has at most $2m$ vertices. Step 1 costs $O(k)$, each augmenting-path search of step 2 costs $O(m)$, and step 3
costs $O(m)$. Along a sequence of such steps on one constraint, each with a nonempty set $\mathit{ER}$, at most $m$ steps
occur, and the total cost is $O(m^2)$; with $p = |X_C|$ and $d$ the maximum size of a domain of $X_C$, it is
$O(p^2 d^2)$.

## Depends on

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md)
- [Régin's GAC filtering of ALLDIFFERENT](regin-filtering-of-alldifferent-from-a-covering-matching.md)
- [Edges lying in some maximum matching](../../../../GraphTheory/matchings-and-flows/edges-in-maximum-matchings/edges-in-some-maximum-matching.md): vital edges
- [Augmenting path](../../../../GraphTheory/matchings-and-flows/berge-s-lemma/is-augmenting-walk.md): the paths of step 2

## Proof depends on

- [Linear bound on the cost of BFS with parents](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-time-le.md):
  each augmenting-path search of step 2, one for each lost matching edge, costs $O(m)$ on a graph with at most $2m$ vertices
- [Berge's lemma](../../../../GraphTheory/matchings-and-flows/berge-s-lemma/berge.md): by the symmetric-difference argument, a
  search from an unmatched variable that finds no augmenting path shows that no matching covers $X_C$
- [A successful augmentation grows the matching by one edge](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/maximum-bipartite-matching/augment-some.md):
  each successful search of step 2 restores one lost matching edge

## Remarks

The source's claims beyond the statement above. Régin gives the count of calls: "In the worst case, the edges of $G$ can be
deleted one by one. Then the previous function will be called $m$ times. So the global complexity is in $O(m^2)$" (p. 366),
and summarizes: "Its space complexity is in $O(pd)$ and its time complexity is in $O(p^2d^2)$" (p. 363).

## Sources

- J.-C. Régin, "A filtering algorithm for constraints of difference in CSPs", *Proceedings of the Twelfth National Conference on Artificial Intelligence (AAAI-94)*, AAAI Press (1994), 362–367, [https://aaai.org/papers/00362-AAAI94-055-a-filtering-algorithm-for-constraints-of-difference-in-csps/](https://aaai.org/papers/00362-AAAI94-055-a-filtering-algorithm-for-constraints-of-difference-in-csps/). Algorithm 3 (DIFF-PROPAGATION), p. 365, and its complexity analysis, p. 366; p. 363 for the summary quoted in Remarks.
