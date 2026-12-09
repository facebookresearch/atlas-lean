# Unique good prefix of a high-scoring word

This page concerns the words of full length whose score under a position weight matrix reaches a threshold. It asks how many prefixes of such a word meet the two conditions that define good words for that threshold.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$. The slice $M[i..j]$ keeps the columns $i$ to $j$ of $M$ and is empty when $i>j$. A word $u=u_1\cdots u_i$ has score $\mathrm{Score}(u,M[1..i])=\sum_{k=1}^{i}M(k,u_k)$, and the empty word scores $0$. For a word $v$ of length $m$, $\mathrm{Score}(v,M)=\mathrm{Score}(v,M[1..m])$. For a slice put

$$\mathrm{WS}(M[i..j])=\sum_{k=i}^{j}\min_{x\in\Sigma} M(k,x),$$

with empty slices scoring $0$. Let $\alpha$ be a real score threshold.

**Good words.** A word $u=u_1\cdots u_i$ with $1\le i\le m$ is good for $\alpha$ if

1. $\mathrm{Score}(u,M[1..i])\ge \alpha-\mathrm{WS}(M[i+1..m])$, and
2. $\mathrm{Score}(u_1\cdots u_{i-1},M[1..i-1])<\alpha-\mathrm{WS}(M[i..m])$.

A good prefix of a word $v$ of length $m$ is a prefix $v_1\cdots v_i$, with $1\le i\le m$, that is good for $\alpha$.

**Lemma.** Assume $\alpha>\mathrm{WS}(M[1..m])$. Every word of length $m$ scoring at least $\alpha$ has exactly one good prefix.

The source states Lemma 4 without the assumption on $\alpha$ ("Let u be a string of $\Sigma^m$ such that Score(u, M) ≥ α. Then there exists a unique prefix v of u such that v is good for α"). The page adds $\alpha>\mathrm{WS}(M[1..m])$ because condition 2 at $i=1$ reads $0<\alpha-\mathrm{WS}(M[1..m])$: for $m=1$, all entries $0$ and $\alpha=0$, every word scores $0\ge\alpha$ but no word has a good prefix.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Expansion

The full word meets condition 1, because $\mathrm{WS}(M[m+1..m])=0$. Condition 2 at position $i$ is the negation of condition 1 for the prefix of length $i-1$, and for $i=1$ it is the assumption $\alpha>\mathrm{WS}(M[1..m])$. Condition 1 is inherited by longer prefixes because $M(i+1,x)\ge \mathrm{WS}(M[i+1..m])-\mathrm{WS}(M[i+2..m])$, so the good prefix is the shortest prefix meeting condition 1, and it is unique.

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 4.
