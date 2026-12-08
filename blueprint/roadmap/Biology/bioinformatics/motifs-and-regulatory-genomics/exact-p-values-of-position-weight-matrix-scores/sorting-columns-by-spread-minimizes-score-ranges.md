# Sorting columns by spread minimizes score ranges

The dynamic program for the score distribution of a position weight matrix on a range of scores processes the columns one by one, and its cost grows with the ranges of prefix scores it visits. This page asks in which order the columns should be placed to make these ranges small in total.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$. The slice $M[i..j]$ keeps the columns $i$ to $j$ of $M$ and is empty when $i>j$. For a slice put

$$\mathrm{BS}(M[i..j])=\sum_{k=i}^{j}\max_{x\in\Sigma} M(k,x),\qquad \mathrm{WS}(M[i..j])=\sum_{k=i}^{j}\min_{x\in\Sigma} M(k,x),$$

with empty slices scoring $0$. The spread of column $i$ is $\delta_i=\mathrm{BS}(M[i..i])-\mathrm{WS}(M[i..i])$, the gap between its largest and smallest entry. Let $\alpha\le\beta$ be the two scores bounding the range $[\alpha,\beta]$ on which the score distribution is computed. After column $i$ the dynamic program visits only the useful prefix scores $s$ with $\alpha-\mathrm{BS}(M[i+1..m])\le s\le\beta-\mathrm{WS}(M[i+1..m])$, a score range of size $\beta-\alpha+\mathrm{BS}(M[i+1..m])-\mathrm{WS}(M[i+1..m])$. The total size of the score ranges visited is

$$\mathrm{SR}(M)=\sum_{i=1}^{m}\bigl(\beta-\alpha+\mathrm{BS}(M[i+1..m])-\mathrm{WS}(M[i+1..m])\bigr).$$

A matrix $N$ is obtained by permutation of $M$ if there is a permutation $\pi$ of $\{1,\dots,m\}$ with $N(\pi_i,x)=M(i,x)$ for every position $i$ and every letter $x\in\Sigma$. Then $\mathrm{SR}(N)$ is defined in the same way from the columns of $N$, with the same $\alpha$ and $\beta$.

**Lemma.** Ordering columns so that $\delta_i=\mathrm{BS}(M[i..i])-\mathrm{WS}(M[i..i])$ is non-increasing minimizes the total size of the score ranges visited: if $\delta_1\ge\cdots\ge\delta_m$, then $\mathrm{SR}(M)\le\mathrm{SR}(N)$ for every matrix $N$ obtained by permutation of $M$.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)
- [Useful intermediate scores for a score range](useful-intermediate-scores-for-a-score-range.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 7.
