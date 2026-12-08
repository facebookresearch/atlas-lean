# Useful intermediate scores for a score range

When the score distribution of a position weight matrix is wanted only on a range of scores, the dynamic program over prefixes need not keep every prefix score. This page asks which prefix values that program must compute.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$, and let letters be drawn i.i.d. from a background distribution $p$ on $\Sigma$. The slice $M[i..j]$ keeps the columns $i$ to $j$ of $M$ and is empty when $i>j$. A word $v=v_1\cdots v_{j-i+1}$ has score $\mathrm{Score}(v,M[i..j])=\sum_{k=i}^{j}M(k,v_{k-i+1})$ under the slice. For a slice $M[i..j]$ put

$$\mathrm{BS}(M[i..j])=\sum_{k=i}^{j}\max_{x\in\Sigma} M(k,x),\qquad \mathrm{WS}(M[i..j])=\sum_{k=i}^{j}\min_{x\in\Sigma} M(k,x),$$

with empty slices scoring $0$. Let $Q(M[1..i],s)$ be the probability that a random word of length $i$ has score $s$ under $M[1..i]$. Let $\alpha\le\beta$ be two scores bounding the range $[\alpha,\beta]$ on which the distribution $Q(M,\cdot)$ is wanted. A prefix value $Q(M[1..i],s)$ is needed (useful) for this range if some word $v$ of length $m-i$ satisfies $\alpha\le s+\mathrm{Score}(v,M[i+1..m])\le\beta$.

**Lemma.** To obtain the distribution on a score range $[\alpha,\beta]$, the only prefix values needed are $Q(M[1..i],s)$ with $\alpha-\mathrm{BS}(M[i+1..m])\le s\le\beta-\mathrm{WS}(M[i+1..m])$.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 2.
