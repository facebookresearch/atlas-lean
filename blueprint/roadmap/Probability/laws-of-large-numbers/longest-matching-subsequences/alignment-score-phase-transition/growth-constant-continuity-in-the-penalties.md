# Continuity of the growth constant in the penalties

For two independent letter sequences drawn i.i.d. from a common law on a countable alphabet, let $a(\mu,\delta)$ be the growth constant of the global alignment score, with mismatch penalty $\mu$ and per-letter deletion penalty $\delta$. On the finite nonnegative quadrant, it is nonincreasing in each penalty and satisfies

$$|a(\mu,\delta)-a(\mu',\delta')|\le |\mu-\mu'|+2|\delta-\delta'|.$$

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Global Score](global-score.md)
- [Growth constant](growth-const.md)

## Proof depends on

- [Align Score](align-score.md)
- [Optimal alignment score](opt-score.md)
- [Optimal alignment score under a joint penalty increase](opt-score-penalty-increase-bound.md)

## Proof

Increasing either penalty cannot increase the score of a fixed alignment: both penalties are multiplied by nonnegative counts. Taking the optimum and then expectations preserves that order. By the bound for a joint increase, raising $\mu$ by $\eta\ge0$ and $\delta$ by $\eta/2$ decreases the optimal score on two length-$n$ words by at most $n\eta$. Take expectations, divide by $n$, and take the supremum over positive lengths in the definition of the growth constant. This gives

$$a(\mu,\delta)-\eta\le a(\mu+\eta,\delta+\eta/2)\le a(\mu,\delta).$$

Let $r$ be the coordinatewise minimum of the two penalty pairs and put $\eta=|\mu-\mu'|+2|\delta-\delta'|$. Both pairs lie coordinatewise between $r$ and $r+(\eta,\eta/2)$. Their growth constants therefore belong to the same interval of width at most $\eta$.

## Sources

- R. Arratia and M. S. Waterman, *A phase transition for the score in matching random sequences allowing deletions*, Ann. Appl. Probab. **4** (1994), 200–225, Lemma 1, p. 205 (monotonicity, joint penalty increase, and continuity). <https://doi.org/10.1214/aoap/1177005208> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-115.pdf)).
