# Dyer-Frieze-Suen probability of unique sequencing-by-hybridization solutions

A uniformly random DNA sequence is the unique string with its k-mer spectrum with high probability when its length is much smaller than 2^k, and with vanishing probability when its length is much larger, so sequencing by hybridization resolves about 2^k bases.

Let $1\le k\le n$, let $X$ be uniform on $\{A,C,G,T\}^n$ and let $\mathrm{spec}_k(X)$ be the multiset of its $n-k+1$ length-$k$ substrings; let $U_{n,k}$ be the event that $X$ is the only string of length $n$ with spectrum $\mathrm{spec}_k(X)$. Let $n\to\infty$ and $k=k(n)$.

**Theorem (Dyer–Frieze–Suen, 1994).** Under the hypotheses above,

$$
\frac{n}{2^{k}}\to0\ \implies\ \mathbb P(U_{n,k})\to1,\qquad \frac{n}{2^{k}}\to\infty\ \implies\ \mathbb P(U_{n,k})\to0 .
$$

Non-uniqueness requires repeated $(k-1)$-words arranged in interleaved pairs or triples; the expected number of repeated $(k-1)$-words is of order $n^2/4^{k}$, which explains the threshold $n\asymp2^k$.

## Depends on

- [De Bruijn multigraph of a string](../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/de-bruijn-edges.md)

## Proof depends on

- [A sequence with an interleaved pair of maximal repeats has a confusable partner](../../sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/exists-confusable-of-interleaved.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SBH spectrum and Eulerian-path ambiguity from repeated (k-1)-mers.
2. Expected numbers of repeated (k-1)-mer pairs and their interleavings.
3. Threshold n ~ 4^{k/2} for uniqueness.

## Sources

- [M. Dyer, A. Frieze and S. Suen, *The Probability of Unique Solutions of Sequencing by Hybridization*, Journal of Computational Biology (1994)](https://doi.org/10.1089/cmb.1994.1.105)
