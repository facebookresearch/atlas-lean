# Shortest common superstring via maximum-overlap Hamiltonian paths

Let $S=(s_1,\ldots,s_m)$ be a list of distinct nonempty strings over an alphabet with decidable
equality. Assume that no string in $S$ is a contiguous substring of another. A common superstring
of $S$ contains every $s_i$ as a contiguous substring. Write $\mathrm{OPT}(S)$ for the minimum
length of such a string.

The overlap graph has one vertex per string and an arc from each $s$ to every other $t$, even
when its weight is zero. The weight $\mathrm{ov}(s,t)$ is the length of the longest suffix of $s$
that is a prefix of $t$ and is shorter than both strings. A Hamiltonian path visits each vertex
once, in the order given by a permutation $\pi$ of $1,\ldots,m$. Its weight is

$$
W(\pi)=\sum_{1\le j<m}\mathrm{ov}(s_{\pi(j)},s_{\pi(j+1)}).
$$

Write $M(\pi)$ for the [overlap merge](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/merge.md)
applied from left to right in this order. Starting with the empty string, append each successive
string without the longest prefix that matches a suffix of the string built so far. For $m=0$ use
the empty path, of weight zero and with empty merge. For $m=1$ the path has weight zero and
its merge is $s_1$.

The shortest common superstrings of $S$ are exactly the strings $M(\pi)$ for maximum-weight
Hamiltonian paths $\pi$. Their length is

$$
\mathrm{OPT}(S)=\sum_{i=1}^m \lvert s_i\rvert-\max_{\pi} W(\pi).
$$

## Depends on

- [Substring-free lists](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/substring-free.md)
- [Common superstring](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)
- [Length of a shortest common superstring](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)
- [Proper overlap](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/overlap.md)
- [Left-to-right overlap merge](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/merge-all.md)

## Proof depends on

- [Overlap of two lists is the greatest matching length](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap-spec.md)
- [Substring-free pairs overlap below full length](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap-lt-of-substring-free.md)
- [Every input string occurs in the left-to-right merge](../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/mem-merge-all-contains.md)

## Expansion

A source stating the characterization in this form or a Lean proof is needed.

## Related topics

- [Greedy merging with arbitrary tie-breaking](../../../ComputerScience/string-algorithms/shortest-common-superstring/shortest-superstring-greedy/greedy-reaches.md)
- [Approximation ratio of the greedy superstring algorithm](../../../ComputerScience/approximation-algorithms/greedy-superstring-ratio/greedy-superstring-approximation-ratio.md)

## Sources

- The Greedy Superstring Conjecture Is False — N. Chukhin et al., arXiv:2609.01365v2 (2026), Sec. 2.1 (overlaps and overlap merges) and Sec. 2.2 (permutations; shortest common superstring as a maximum-weight Hamiltonian path in the overlap graph, after Blum, Jiang, Li, Tromp and Yannakakis). <https://arxiv.org/abs/2609.01365v2>
- An Eulerian path approach to DNA fragment assembly — P. A. Pevzner, H. Tang, M. S. Waterman, PNAS 2001 (PubMed Central PMC55524), Introduction (the overlap–layout formulation leads to the Hamiltonian path problem). <https://pmc.ncbi.nlm.nih.gov:443/articles/PMC55524/>
