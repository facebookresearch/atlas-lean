# Cycle-cover analysis behind the upper bound

Englert, Matsakis and Veselý analyze GREEDY by comparing a path and a cycle cover on the same input strings. For a finite nonempty substring-free set of nonempty strings, take the complete directed graph on the strings, including loops. For an edge from $s$ to $t$, its overlap is the length of the longest suffix of $s$ that is a prefix of $t$ (a proper border if $s=t$); its prefix length is $|s|$ minus this overlap. A cover consists of vertex-disjoint directed cycles covering all vertices.

The proof breaks into two parts:

1. For the cover built by MGREEDY, let $o$ be the sum of the overlaps of the last edges added to the respective cycles and $w$ the sum of the prefix lengths of all cover edges. MGREEDY scans edges in nonincreasing overlap order, permitting a cycle to close but never giving a vertex two incoming or two outgoing edges. Separate the small, large and extra-large cycles of Definition 4 to establish Theorem 3's estimate $o\le n+\beta w$, where $n$ is the optimal superstring length and $\beta=(\sqrt{67}-4)/3$.
2. GREEDY scans the edges without allowing cycles. Isolate the innermost back edges rejected for closing a cycle and the paths they would close (the *culprit cycles*). Write $o_c$ and $w_c$ for their closing overlaps and prefix lengths, summed as above. Appendix A.1 uses two distinct ingredients: equation (12) compares the greedy output length with $2n+o_c-w_c$, and Blum et al.'s Lemma 15 recovers the culprit cycles by running MGREEDY on just their strings, retaining the original edge order, including ties. This restriction is where the first part's estimate is needed.

## Depends on

- [Substring-free input](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Directed proper overlap, including self-overlap](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/overlap.md)
- [Length of a shortest common superstring](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)
- [GREEDY executions](../../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)

## Proof depends on

- [MGREEDY's optimal cycle cover and its comparison with a shortest superstring](../../string-algorithms/shortest-common-superstring/greedy-shortest-common-superstring-is-a-4-approximation-scs-is-max-snp.md), the cycle-cover part of the Blum–Jiang–Li–Tromp–Yannakakis analysis.

## Sources

- M. Englert, N. Matsakis and P. Veselý, [*Approximation Guarantees for Shortest Superstrings: Simpler and Better*](https://doi.org/10.4230/LIPIcs.ISAAC.2023.29), ISAAC 2023, §§2.1–2.3 (in particular Theorem 3 and Definition 4), §3, Appendix B and Appendix A.1, equation (12) and the application of Blum et al.'s Lemma 15.
