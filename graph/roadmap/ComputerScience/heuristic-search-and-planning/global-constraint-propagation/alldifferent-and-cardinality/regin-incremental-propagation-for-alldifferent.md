# Régin's incremental propagation for ALLDIFFERENT

Let $G$ be the [value graph](alldifferent-constraint.md) of a constraint $\mathrm{ALLDIFFERENT}(X_C)$, with $m$ edges, and
let $M$ be a matching of $G$ covering $X_C$. Régin's propagation step DIFF-PROPAGATION$(G, M, ER)$ receives a nonempty set
$ER$ of $k$ edges to remove (values deleted from domains for other reasons) and:

1. removes the edges of $ER$ from $G$ and from $M$, and fails if one of them is vital, that is, belongs to every maximum
   matching of $G$;
2. if a matching edge was removed, computes from the remaining matching, of cardinality $|M| - k$ at worst, a matching
   covering $X_C$ by the Hopcroft–Karp algorithm, and fails if none exists;
3. removes from $G$, by [Régin's filtering from a covering matching](regin-filtering-of-alldifferent-from-a-covering-matching.md),
   every edge that belongs to no matching covering $X_C$, and returns the removed edges.

Step 1 costs $O(k)$, step 2 costs $O(\sqrt k\, m)$ and step 3 costs $O(m)$. Starting from a matching covering $X_C$, along a
sequence of such steps on one constraint, each with a nonempty set $ER$, the total cost is $O(m^2)$, with $m$ the initial
number of edges; with $p = |X_C|$ and $d$ the maximum size of a domain of $X_C$, it is $O(p^2 d^2)$.

## Depends on

- [The ALLDIFFERENT constraint and its value graph](alldifferent-constraint.md)
- [Régin's filtering of ALLDIFFERENT from a covering matching](regin-filtering-of-alldifferent-from-a-covering-matching.md)
- [Edges lying in some maximum matching](../../../../GraphTheory/matchings-and-flows/edges-in-maximum-matchings/edges-in-some-maximum-matching.md): vital edges
- [Hopcroft–Karp](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/maximum-bipartite-matching/hopcroft-karp.md)

## Remarks

The source's claims beyond the statement above. Régin gives the count of calls: "In the worst case, the edges of $G$ can be
deleted one by one. Then the previous function will be called $m$ times. So the global complexity is in $O(m^2)$" (p. 366),
and summarizes: "Its space complexity is in $O(pd)$ and its time complexity is in $O(p^2d^2)$" (p. 363).

## Sources

- J.-C. Régin, "A filtering algorithm for constraints of difference in CSPs", in *Proceedings of the Twelfth National Conference on Artificial Intelligence (AAAI-94)*, AAAI Press (1994), 362–367, <https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf>: Algorithm 3 (DIFF-PROPAGATION), p. 365, and its complexity analysis, p. 366, citing Theorem 3 of Hopcroft and
  Karp (1973) for step 2.
- J. E. Hopcroft and R. M. Karp, "An $n^{5/2}$ algorithm for maximum matchings in bipartite graphs", *SIAM Journal on
  Computing* 2(4) (1973), 225–231, doi:10.1137/0202019. Theorem 3 (phase bound), used by Régin for step 2.
