# Extensions of a good word reach the threshold

This page concerns the threshold test for a position weight matrix. It asks whether a word that is good for a threshold can still score below that threshold once it is extended to full length.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$. The slice $M[i..j]$ keeps the columns $i$ to $j$ of $M$ and is empty when $i>j$. A word $u=u_1\cdots u_i$ has score $\mathrm{Score}(u,M[1..i])=\sum_{k=1}^{i}M(k,u_k)$, and the empty word scores $0$. For a word $v$ of length $m$, $\mathrm{Score}(v,M)=\mathrm{Score}(v,M[1..m])$. For a slice put

$$\mathrm{WS}(M[i..j])=\sum_{k=i}^{j}\min_{x\in\Sigma} M(k,x),$$

with empty slices scoring $0$. Let $\alpha$ be a real score threshold.

**Good words.** A word $u=u_1\cdots u_i$ with $1\le i\le m$ is good for $\alpha$ if

1. $\mathrm{Score}(u,M[1..i])\ge \alpha-\mathrm{WS}(M[i+1..m])$, and
2. $\mathrm{Score}(u_1\cdots u_{i-1},M[1..i-1])<\alpha-\mathrm{WS}(M[i..m])$.

**Lemma.** Every extension of a good word to length $m$ scores at least $\alpha$: if $u$ of length $i$ is good for $\alpha$, then $\mathrm{Score}(uw,M)\ge\alpha$ for every word $w$ of length $m-i$.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Expansion

Since every column score is at least its minimum, $\mathrm{Score}(uw,M)\ge \mathrm{Score}(u,M[1..i])+\mathrm{WS}(M[i+1..m])$, which gives the lemma by condition 1.

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 3.
