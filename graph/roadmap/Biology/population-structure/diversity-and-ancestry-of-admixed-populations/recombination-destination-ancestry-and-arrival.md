# Destination ancestry and arrival time after recombination

**Lemma (Gravel, arXiv v2, pp. 11–12, conditional probability preceding equation (2)).** In the infinite-population Markovian Wright–Fisher migration model without drift, let $T\ge 3$ be an integer and number generations backward from the present, generation $0$, to the first migration generation $T-1$. Let $\mathcal P$ be the finite set of source populations. For each $q\in\mathcal P$ and $s\in\{0,\ldots,T-1\}$, let $m_q(s)\ge 0$ be the fraction replaced by migrants from source population $q$ in generation $s$. Put $m(s)=\sum_{r\in\mathcal P}m_r(s)\le 1$, with $m(T-1)=1$.

When tracing a lineage backward, at each reached generation $s$ it stops at a migrant arrival from source $q$ with probability $m_q(s)$ for each $q\in\mathcal P$. With the remaining probability $1-m(s)$ it continues to generation $s+1$, where the next draw is independent of the preceding draws. A recombination in generation $\tau\in\{1,\ldots,T-2\}$ draws the downstream lineage from the post-migration population at generation $\tau+1$, independently of the upstream states. Thus the backward trace starts at $\tau+1$ and cannot encounter an arrival in generation $\tau$ or in a more recent generation.

Let $(q,u)$ denote a possible downstream state, with ancestry $q\in\mathcal P$ and migrant arrival generation $u\in\{0,\ldots,T-1\}$. Its conditional probability is

$$
P(q,u\mid\tau)=
\begin{cases}
0,&u\le\tau,\\
m_q(u)\displaystyle\prod_{s=\tau+1}^{u-1}(1-m(s)),&u\ge\tau+1.
\end{cases}
$$

The product is $1$ when $u=\tau+1$. The factors account for no replacement in the intervening generations before arrival from source $q$.

## Sources

- S. Gravel, *Population genetics models of local ancestry* (2012), <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, arXiv v2, “General incoming migration in the absence of drift,” pp. 11–12, displayed conditional probability $P(p,t\mid\tau)$ preceding equation (2).
