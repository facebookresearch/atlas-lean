# Tarhio-Ukkonen greedy superstring compression bound

The greedy algorithm for shortest common superstrings, which repeatedly merges two strings with maximum overlap, always achieves at least half of the optimal compression.

Let $S=\{s_1,\dots,s_m\}$ be strings, none a substring of another, with total length $\lVert S\rVert=\sum_i\lvert s_i\rvert$. For a superstring $w$ of $S$ its compression is $\lVert S\rVert-\lvert w\rvert$; let $\mathrm{opt}_c(S)$ be the maximum compression over all superstrings, and let GREEDY repeatedly replace two strings with maximum overlap by their merge.

**Theorem (Tarhio–Ukkonen, 1988).** Under the hypotheses above, the superstring $w_G$ produced by GREEDY satisfies

$$
\lVert S\rVert-\lvert w_G\rvert\ \ge\ \tfrac12\,\mathrm{opt}_c(S),
$$

The factor $\tfrac12$ is attained asymptotically by suitable examples. The proof compares greedy merges with an optimal merge order using the overlap inequality $\mathrm{ov}(a,b)+\mathrm{ov}(c,d)\ge\mathrm{ov}(a,d)+\mathrm{ov}(c,b)$, valid for distinct substring-free strings whenever $\mathrm{ov}(a,b)\ge\max\{\mathrm{ov}(a,d),\mathrm{ov}(c,b)\}$.

## Depends on

- [Largest overlap of two lists](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap.md)

## Proof depends on

- [Largest overlap of two lists](../../../../ComputerScience/string-algorithms/shortest-common-superstring/string-overlap-and-merge/overlap.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Overlap graph and compression measure of a superstring.
2. Monge-type overlap inequalities used to compare greedy merges with an optimal ordering.
3. Proof of the 1/2 compression ratio and tightness example.

## Sources

- [J. Tarhio and E. Ukkonen, *A greedy approximation algorithm for constructing shortest common superstrings*, Theoretical Computer Science (1988)](https://doi.org/10.1016/0304-3975(88)90167-3)
