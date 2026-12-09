# Lifetime bound from shorter clauses

Let $u\ge k\ge3$ be integers, and let $S$ be any set of Boolean assignments on $u$ variables. Write $q_d(S)$ for the probability that no member of $S$ satisfies all of $d$ independent uniform proper $(k-1)$-clauses. Let $\tau_k(S)$ be the sum, over prefix lengths $m\ge0$, of the probability that some member of $S$ survives $m$ independent uniform proper $k$-clauses. In particular $\tau_k(\varnothing)=0$.

Set $\beta=k/(k-1)$. There is a constant $C_k>0$ depending only on $k$ such that, for every integer $d\ge1$,

$$
\tau_k(S)\,q_d(S)^\beta\le C_k d^\beta.
$$

The product form also applies when $q_d(S)=0$: it does not divide by the killing probability.

## Proof idea

Replace the shorter clauses one at a time by independent blocks of proper $k$-clauses. When $q_d(S)>0$, the block length can be chosen so the replacement kills $S$ with probability at least $q_d(S)/2$. Successive independent blocks then bound the lifetime by a geometric waiting time.

## Depends on

- [Proper-clause streams, survival and first failure](../proper-clause-stream-and-survival.md)
- [Survival sum formula for lifetime](../lifetime-eq-tsum.md)

## Proof depends on

The sequential replacement inequality for independent blocks (Lemma 2.2 in the source below).

## Sources

- OpenAI, [the lifetime exponent and constant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/MarkovReplacement.lean#L338-L342) and [the proof of `lifetime_product`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/SATVariance/MarkovReplacement.lean#L381-L425).
- OpenAI, [*Variance of the Random k-SAT Hitting Time*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Variance-of-the-Random-k-SAT-Hitting-Time-September-27-2026/article.pdf), Proposition 2.3, equation (2.8).
