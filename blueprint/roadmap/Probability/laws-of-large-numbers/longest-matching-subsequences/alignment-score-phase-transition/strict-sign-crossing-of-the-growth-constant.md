# Strict sign crossing of the growth constant

Let $a(\mu,\delta)$ be the growth constant for global alignments of two independent sequences of i.i.d. letters from the same law on a countable alphabet. For finite $\mu,\delta\ge0$ and $\eta>0$,

$$a(\mu+\eta,\delta+\eta)\le a(\mu,\delta)-\frac{\eta}{1+\mu+2\delta}\bigl(1-a(\mu,\delta)\bigr).$$

In particular, at a point with $a(\mu,\delta)=0$, increasing both penalties by the same positive amount makes the growth constant negative. If $\mu,\delta>0$, decreasing both by the same amount $0<\eta\le\min(\mu,\delta)$ makes it positive. This is a crossing along the diagonal direction, not a claim that the zero set is affine or that either penalty separately gives strict monotonicity.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Growth constant](growth-const.md)

## Proof depends on

- [Is Alignment](is-alignment.md)
- [Align Score](align-score.md)
- [Optimal alignment score](opt-score.md)

## Proof

In an alignment of two length-$n$ words, write $m$ for the number of matches, $r$ for the number of mismatches, and $d=n-m-r$ for the number of deletions in each word. Its score is $s=m-\mu r-2\delta d=n-(1+\mu)r-(1+2\delta)d$. Thus $n-s\le(1+\mu+2\delta)(r+d)$. Increasing both penalties by $\eta$ lowers its score by $\eta(r+2d)$, at least $\eta(n-s)/(1+\mu+2\delta)$.

Write $c=\eta/(1+\mu+2\delta)>0$. The new score of any alignment is at most $(1+c)s-cn$. Since the coefficient of $s$ is positive, taking the optimum over the same alignments gives $S'_n\le(1+c)S_n-cn$. Take expectations, divide by $n$, and take the supremum over positive lengths. The affine upper bound has positive slope, so this gives the stated inequality.

If $a=0$ the bound for the increased pair is strictly negative. For a decrease that remains in the nonnegative quadrant, apply the inequality at the decreased pair with its corresponding $c>0$. Its upper comparison point is the original pair, so $0\le(1+c)a(\mu-\eta,\delta-\eta)-c$, which gives strictly positive growth constant there.

## Sources

- R. Arratia and M. S. Waterman, *A phase transition for the score in matching random sequences allowing deletions*, Ann. Appl. Probab. **4** (1994), 200–225, Lemma 1 and the following remark, p. 205 (strict diagonal direction near the zero level, not strict monotonicity in each parameter). <https://doi.org/10.1214/aoap/1177005208> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-115.pdf)).
