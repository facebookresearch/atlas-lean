# Prob i Union eq one iff cond

Let $E_n$ be increasing measurable events on a probability space, indexed from zero.
Their union has probability one if and only if at least one of the following holds:
$P(E_0)=1$; some $P(E_{n+1}\mid E_n^c)=1$ with $P(E_n^c)>0$; or there are strictly
increasing indices $t_i$ with every $P(E_{t_i}^c)>0$ and
$\sum_{i\ge0}P(E_{t_{i+1}}\mid E_{t_i}^c)=\infty$.

## Sources

- [Mike Steel, *Reflections on the extinction-explosion dichotomy* (§2, Lemma 1)](<https://arxiv.org/abs/1409.4713>) (not read; unverified).
