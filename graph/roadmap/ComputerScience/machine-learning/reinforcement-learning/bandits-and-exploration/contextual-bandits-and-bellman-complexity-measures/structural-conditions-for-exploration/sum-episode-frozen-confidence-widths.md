# Summing confidence widths frozen at episode start

Let $\mathcal S,\mathcal A$ be finite nonempty sets with sizes $S,A$. Fix positive integers $m,\tau$ and let $U=m\tau$. Consider any sequence of pairs $(s_t,a_t)\in\mathcal S\times\mathcal A$ for $t=1,\ldots,U$. Let $t_k=(k-1)\tau+1$ for $1\le k\le m$ and let $N_t(s,a)$ count occurrences of $(s,a)$ strictly before $t$. Use the episode-start radii

$$
\beta_k(s,a)=\sqrt{\frac{14S\log(2SAm t_k)}{\max\{1,N_{t_k}(s,a)\}}},
$$

where $\log$ is the natural logarithm. The count in each radius stays fixed throughout its episode.

**Lemma.** For $L=14S\log(2SAmU)$, the cumulative clipped width satisfies

$$
\sum_{k=1}^m \sum_{t=t_k}^{t_k+\tau-1}\min\{\beta_k(s_t,a_t),1\}\le 2\tau SA+2\sqrt{2LSAU}.
$$

## Proof

For any pair $(s,a)$, visits in episodes starting with $N_{t_k}(s,a)\le\tau$ account for at most $2\tau$ visits. Indeed, through the last such episode the count grows from at most $\tau$ at its start by at most $\tau$ more. Their total clipped contribution over all pairs is at most $2\tau SA$.

In an episode with $N_{t_k}(s,a)>\tau$, any visit at time $t$ to that pair satisfies $N_t(s,a)+1\le N_{t_k}(s,a)+\tau\le 2N_{t_k}(s,a)$. Its contribution is at most $\sqrt{2L}/\sqrt{N_t(s,a)+1}$. Write $n_{s,a}=N_{U+1}(s,a)$. Over the visits to a fixed pair the successive values of $N_t(s,a)+1$ are $1,\ldots,n_{s,a}$. Including all these visits in the bound can only increase it. The sum of $j^{-1/2}$ for $j=1,\ldots,n_{s,a}$ is at most $2\sqrt{n_{s,a}}$ by integral comparison and is zero for $n_{s,a}=0$. Cauchy–Schwarz and $\sum_{(s,a)\in\mathcal S\times\mathcal A}n_{s,a}=U$ give $\sum_{(s,a)\in\mathcal S\times\mathcal A}\sqrt{n_{s,a}}\le\sqrt{SAU}$. Adding the two contributions proves the bound.

## Depends on

- [Episode-start confidence sets for rewards and transitions](episodic-reward-transition-confidence-sets.md)

## Proof depends on

- Cauchy–Schwarz and the sum–integral comparison for a decreasing nonnegative function.

## Sources

- I. Osband, D. Russo, and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior Sampling*, NeurIPS 2013, arXiv:1306.0940v5, Appendix B, “Bounding the sum of confidence set widths,” p. 10. <https://arxiv.org/pdf/1306.0940v5>
