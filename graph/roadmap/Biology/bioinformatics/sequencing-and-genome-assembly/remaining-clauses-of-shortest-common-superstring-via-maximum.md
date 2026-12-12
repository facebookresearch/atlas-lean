# Shortest common superstring via maximum-overlap Hamiltonian paths

String overlap, merging and their specification are separate definitions and are not part of this node. This node
collects the shortest-common-superstring clauses.

## Expansion

A sound expansion has separate pages for:

1. **Overlap characterization.** For a substring-free collection $s_1, \dots, s_m$ of distinct nonempty strings, with
   $\mathrm{ov}(s, t)$ the length of the longest suffix of $s$ that is a prefix of $t$ and is shorter than both, every shortest common
   superstring is obtained from some ordering $\pi$ by merging consecutive strings with maximal overlap, and its length is
   $\sum_i \lvert s_i \rvert - \max_\pi \sum_j \mathrm{ov}(s_{\pi(j)}, s_{\pi(j+1)})$; equivalently, a maximum-weight Hamiltonian path
   problem in the overlap graph.
2. **Greedy merging,** as a separate algorithm; its approximation ratio is the research question of the related page.

## Depends on

- [Substring-free inputs](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md), [common superstrings](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md) and their [minimum length](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md).
- [Directed proper overlap](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/overlap.md) and [merge along that overlap](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/merge-str.md). An ordering of the input strings gives a Hamiltonian path: it visits each string once, with an arc's weight given by the directed overlap length.
- [Greedy executions](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md) for the separate greedy-merging clause.

## Proof depends on

- For distinct words $a,b$ in a substring-free set, [the target-length bound](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap-lt-of-substring-free.md) gives $\mathrm{ov}(a,b)<|b|$; Tarhio and Ukkonen (§2, definition of overlap after Lemma 1) show that if $a=uv$ and $b=vw$ overlap along $v$, then both $u$ and $w$ are nonempty.
- For the path-to-string direction, projecting the strings along a fixed ordering gives a common superstring. Its length is the total input length minus the sum of the adjacent overlaps (Tarhio and Ukkonen, §2, construction before Lemma 2).
- For the converse, order occurrences by their starting positions in a shortest common superstring. Each adjacent pair meets in its maximal overlap (Tarhio and Ukkonen, §2, Lemma 2).

## Related topics

- [The exact worst-case length ratio of GREEDY](../../../ComputerScience/approximation-algorithms/greedy-superstring/exact-ratio-question.md)

## Sources

- J. Tarhio and E. Ukkonen, [*A greedy approximation algorithm for constructing shortest common superstrings*](https://doi.org/10.1016/0304-3975(88)90167-3), Theoretical Computer Science 57 (1988), [§2, definition of overlap after Lemma 1](https://users.aalto.fi/~tarhio/papers/greedy.pdf#page=2), path projection, Lemma 2 and Theorem 3; their auxiliary start and end vertices have zero-weight incident path arcs.

- The Greedy Superstring Conjecture Is False — N. Chukhin et al., arXiv:2609.01365v2 (2026), Sec. 2.1 (overlaps and overlap merges) and Sec. 2.2 (permutations; shortest common superstring as a maximum-weight Hamiltonian path in the overlap graph, after Blum, Jiang, Li, Tromp and Yannakakis). <https://arxiv.org/abs/2609.01365v2>
- An Eulerian path approach to DNA fragment assembly — P. A. Pevzner, H. Tang, M. S. Waterman, PNAS 2001 (PubMed Central PMC55524), Introduction (the overlap–layout formulation leads to the Hamiltonian path problem). <https://pmc.ncbi.nlm.nih.gov:443/articles/PMC55524/>
