# PWM P-value as a sum over good prefixes

This page concerns the P-value of a score threshold for a position weight matrix under an i.i.d. background. It asks how that P-value is written with the score distributions of prefixes, by grouping the words that reach the threshold according to their good prefixes.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$, and let letters be drawn i.i.d. from a background distribution $p$ on $\Sigma$. The slice $M[i..j]$ keeps the columns $i$ to $j$ of $M$ and is empty when $i>j$. A word $u=u_1\cdots u_i$ has score $\mathrm{Score}(u,M[1..i])=\sum_{k=1}^{i}M(k,u_k)$, the empty word scores $0$, and $\mathrm{Score}(u,M)=\mathrm{Score}(u,M[1..m])$ for a word of length $m$. For a slice put

$$\mathrm{WS}(M[i..j])=\sum_{k=i}^{j}\min_{x\in\Sigma} M(k,x),$$

with empty slices scoring $0$. Let $Q(M[1..i],s)$ be the probability that a random word of length $i$ has score $s$ under $M[1..i]$, so $Q(M[1..0],s)$ is $1$ for $s=0$ and $0$ otherwise. Let $\mathrm{P\text{-}value}(M,\alpha)=\Pr[\mathrm{Score}(u,M)\ge\alpha]$ for a random word $u$ of length $m$.

**Good words.** A word $u=u_1\cdots u_i$ with $1\le i\le m$ is good for $\alpha$ if

1. $\mathrm{Score}(u,M[1..i])\ge \alpha-\mathrm{WS}(M[i+1..m])$, and
2. $\mathrm{Score}(u_1\cdots u_{i-1},M[1..i-1])<\alpha-\mathrm{WS}(M[i..m])$.

If $\alpha\le\mathrm{WS}(M[1..m])$, every word scores at least $\alpha$ and $\mathrm{P\text{-}value}(M,\alpha)=1$, so this page assumes $\alpha>\mathrm{WS}(M[1..m])$.

**Lemma.** Assume $\alpha>\mathrm{WS}(M[1..m])$. Then

$$\mathrm{P\text{-}value}(M,\alpha)=\sum_{\substack{1\le i\le m,\ x\in\Sigma,\ s<\alpha-\mathrm{WS}(M[i..m])\\ s+M(i,x)\ge\alpha-\mathrm{WS}(M[i+1..m])}} Q(M[1..i-1],s)\,p(x).$$

The source states Lemma 5 without the assumption on $\alpha$, and it inherits the assumption from Lemma 4: for $m=1$, all entries $0$ and $\alpha=0$, the P-value is $1$ but no word has a good prefix, so the displayed sum is $0$.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)
- [Extensions of a good word reach the threshold](extensions-of-a-good-word-reach-the-threshold.md)
- [Unique good prefix of a high-scoring word](unique-good-prefix-of-a-high-scoring-word.md)

## Expansion

By the two lemmas this page builds on, the words scoring at least $\alpha$ are partitioned by their good prefixes. The probability of the block with good prefix ending in letter $x$ at position $i$, whose first $i-1$ letters score $s$, is $Q(M[1..i-1],s)p(x)$. The dynamic program therefore stops extending a prefix as soon as it becomes good, and prefix scores at or above $\alpha-\mathrm{WS}(M[i..m])$ never need to be stored.

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 5.
