# Episode-start confidence sets for rewards and transitions

Let $\mathcal S,\mathcal A$ be finite nonempty sets of sizes $S,A$. Fix positive integers $m,\tau$, an episode $k\in\{1,\ldots,m\}$, and its start time $t_k=(k-1)\tau+1$. In a fixed true model $M^*$, an outcome observed on a visit to $(s,a)$ has a pair-specific law, conditional on the past and the pair chosen. This law gives a reward in $[0,1]$ with mean $r^{M^*}(s,a)$ and a successor in $\mathcal S$ with distribution $P^{M^*}(\cdot\mid s,a)$. Pairs may be visited adaptively, but each pair is selected before its outcome is observed.

Let $N_{t_k}(s,a)$ be the number of visits to $(s,a)$ strictly before $t_k$. Write $\widehat r_k(s,a)$ and $\widehat P_k(\cdot\mid s,a)$ for the mean of the observed rewards and the empirical distribution of observed successors on those visits. For a pair with no visits, use any fixed mean in $[0,1]$ and any fixed probability distribution on $\mathcal S$. Define

$$
\beta_k(s,a)=\sqrt{\frac{14S\log(2SAm t_k)}{\max\{1,N_{t_k}(s,a)\}}},
$$

where $\log$ is the natural logarithm. The confidence set $\mathcal C_k$ consists of the models $M$ on the same state and action sets for which, for every $(s,a)\in\mathcal S\times\mathcal A$,

$$
|\widehat r_k(s,a)-r^M(s,a)|\le\beta_k(s,a),\qquad \sum_{x\in\mathcal S}|\widehat P_k(x\mid s,a)-P^M(x\mid s,a)|\le\beta_k(s,a).
$$

**Lemma.** For every fixed true model, $\mathbb P(M^*\notin\mathcal C_k)\le 1/m$. If instead $M^*$ is drawn from a prior and $M_k$ is drawn from its posterior given the pre-episode observation history, then

$$
\mathbb P(M^*\notin\mathcal C_k)=\mathbb P(M_k\notin\mathcal C_k)\le 1/m.
$$

## Proof

For a fixed true model, generate the outcomes by drawing an independent sequence with the pair's outcome law for each pair, revealing the next outcome in its sequence whenever that pair is visited. The empirical estimates on $n$ visits are those of a length-$n$ prefix. Controlling all prefixes of lengths $1$ through $t_k-1$ avoids conditioning on the adaptive number of visits. For zero visits the inequalities hold because $\beta_k(s,a)>2$, the reward error is at most $1$, and the transition distance is at most $2$.

Put $B=2SAm t_k$ and $b_n=\sqrt{14S\log(B)/n}$ for $n\ge 1$. For a fixed pair and prefix length $n$, Hoeffding's inequality bounds the reward failure probability by $2B^{-28S}$. For two probability distributions $p,q$ on $\mathcal S$, their $\ell^1$ distance is $2\max_{D\subseteq\mathcal S}\sum_{x\in D}(p(x)-q(x))$. Apply the one-sided Hoeffding inequality to the indicators of successor membership in each $D$ and take a union bound over the $2^S$ subsets. The transition failure probability is at most $2^S B^{-7S}$. Each probability is at most $1/B$ since $B\ge 2$ and $S\ge 1$. Summing over the pairs and prefix lengths bounds total failure by $2SA(t_k-1)/B\le 1/m$.

Averaging this bound over the prior gives true-model coverage in the random-model case. The posterior-sampling identity applied to the indicator of nonmembership in the history-determined $\mathcal C_k$ gives the equality of failure probabilities.

## Proof depends on

- [Posterior sampling preserves the conditional model law](posterior-sampling-identity.md)
- Hoeffding's inequality for independent observations in $[0,1]$ and the union bound.

## Sources

- I. Osband, D. Russo, and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior Sampling*, NeurIPS 2013, arXiv:1306.0940v5, §5.2, confidence-set definition and coverage argument around equations (7)–(8), pp. 6–7. <https://arxiv.org/pdf/1306.0940v5>
