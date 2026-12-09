# Cayley's formula for transposition word length in the symmetric group

For every $n \ge 1$ and every permutation $\pi \in S_n$, the minimum number of transpositions needed to express $\pi$ equals $n - c(\pi)$, where $c(\pi)$ is the total number of disjoint cycles of $\pi$ including fixed points.

Let $n \ge 1$ and let $S_{\mathrm{all}} = \{(i\,j) : 1 \le i < j \le n\} \subseteq S_n$ be the generating set of all $\binom{n}{2}$ transpositions. For each $\pi \in S_n$, let $c(\pi)$ denote the number of cycles in the disjoint cycle decomposition of $\pi$, counting each fixed point as a $1$-cycle (so $1 \le c(\pi) \le n$ and $c(\mathrm{id}) = n$). Then the Cayley distance $\ell_{S_{\mathrm{all}}}(\pi) = d_{S_{\mathrm{all}}}(\mathrm{id}, \pi)$ of $\pi$ from the identity satisfies

$$\ell_{S_{\mathrm{all}}}(\pi) = n - c(\pi).$$

Multiplying $\pi$ by a transposition $(i\,j)$ splits a cycle into two if $i$ and $j$ lie in the same cycle of $\pi$ (increasing $c$ by $1$) and merges two cycles into one if $i$ and $j$ lie in different cycles of $\pi$ (decreasing $c$ by $1$); thus every transposition changes $n - c(\pi)$ by $\pm 1$, and each $k$-cycle factors into $k - 1$ transpositions.

## Depends on

- [Full cycle type of a permutation of a finite set, fixed points included](../symmetric-groups/permutation-cycle-type.md)
- [Word distance of a finite subset of a group](../../geometric-group-theory/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Full cycle type of a permutation of a finite set, fixed points included](../symmetric-groups/permutation-cycle-type.md)
- [Word distance of a finite subset of a group](../../geometric-group-theory/hilbert-space-compression/word-dist.md)

## Sources

- A. Cayley, *Note on the theory of permutations*, Philos. Mag. (3) 34(232) (1849), 527–529, [DOI: 10.1080/14786444908646287](https://doi.org/10.1080/14786444908646287).
- P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph Series 11 (1988), Chapter 6, Section B, [DOI: 10.1214/lnms/1215467407](https://doi.org/10.1214/lnms/1215467407).
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012), Section 1.3, [DOI: 10.1017/cbo9781139058520](https://doi.org/10.1017/cbo9781139058520).
