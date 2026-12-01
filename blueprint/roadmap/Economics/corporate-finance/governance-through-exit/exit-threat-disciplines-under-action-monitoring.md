# Uniqueness and discipline of interior exit equilibria under action monitoring

In the [model of exit by an informed large shareholder](exit-threat-model.md) with action-only monitoring and liquidity-shock probability $\theta \in (0, 1)$, consider equilibria in cutoff strategies with an interior cutoff, below $\bar\delta$.

1. In Model B the manager takes the action if and only if $\tilde\delta \le x_B$, and the large shareholder sells if the action is taken, where $x_B$ solves
$$
\beta - (1 - \theta)\,\omega_1\,E_s(x_B) - \omega_2 x_B = 0, \qquad E_s(x) = \frac{\Pr(\tilde\delta \le x)\,\mathbb{E}(\tilde\delta \mid \tilde\delta \le x)}{\theta + (1 - \theta)\Pr(\tilde\delta < x)}.
$$
There is at most one such cutoff, and it satisfies $x_B < \beta/\omega_2$, so such an equilibrium is disciplining.
2. In Model G the manager takes the action if and only if $\tilde\delta \ge x_G$, and the large shareholder sells if the action is not taken, where $x_G$ solves
$$
-\beta + (1 - \theta)\,\omega_1\bigl(E_{ns}(x_G) - E_s(x_G)\bigr) + \omega_2 x_G = 0,
$$
$$
E_s(x) = \frac{\theta\Pr(\tilde\delta \ge x)\,\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x)}{\theta + (1 - \theta)\Pr(\tilde\delta < x)}, \qquad E_{ns}(x) = \mathbb{E}(\tilde\delta \mid \tilde\delta \ge x).
$$
There is at most one such cutoff, and it satisfies $x_G < \beta/\omega_2$.
3. If both interior cutoffs exist for the same $\beta$, $\theta$, $\omega_1$, $\omega_2$ and distribution of $\tilde\delta$, then $x_G < x_B$.

Here $E_s$ and $E_{ns}$ are the market's expectations of $\tilde a\tilde\delta$ after a sale and after no sale by the large shareholder; in Model B, $E_{ns} = 0$. Existence of an interior cutoff is not part of this statement.

## Depends on

- [Exit by an informed large shareholder as a disciplining device](exit-threat-model.md)

## Proof depends on

No page of this wiki. The source proof (its appendix, Proposition 1) writes the gap between the prices after a sale and after no sale as a conditional expectation of $\tilde\delta$ times a factor $(1 - C(x))/(1 - (1 - \theta)C(x))$, $C(x) = \Pr(\tilde\delta \ge x)$, which is nondecreasing in the cutoff $x$; the cutoff equations then give $x_B, x_G < \beta/\omega_2$, and the comparison of the two models gives $x_G < x_B$. It uses three elementary facts about the continuous distribution of $\tilde\delta$ on $[0, \bar\delta]$:

1. $\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x)$ is nondecreasing in $x$ where $\Pr(\tilde\delta \ge x) > 0$. For $x < x'$, with $p = \Pr(x \le \tilde\delta < x' \mid \tilde\delta \ge x)$, it equals $p\,\mathbb{E}(\tilde\delta \mid x \le \tilde\delta < x') + (1 - p)\,\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x') \le p\,x' + (1 - p)\,\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x') \le \mathbb{E}(\tilde\delta \mid \tilde\delta \ge x')$, since $\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x') \ge x'$.
2. $\mathbb{E}(\tilde\delta \mid \tilde\delta \le x)$ is nondecreasing in $x$, by the symmetric argument.
3. For $x$ in the interior of the support, $\mathbb{E}(\tilde\delta \mid \tilde\delta \ge x) > x > \mathbb{E}(\tilde\delta \mid \tilde\delta \le x)$: the distribution has no atom at $x$, so $\tilde\delta > x$ almost surely on the event $\{\tilde\delta \ge x\}$, which has positive probability, and symmetrically below.

## Sources

- A. R. Admati and P. Pfleiderer, "The “Wall Street Walk” and Shareholder Activism: Exit as a Form of Voice", *Review of Financial Studies* 22(7):2645–2685, 2009, [doi:10.1093/rfs/hhp037](https://doi.org/10.1093/rfs/hhp037), Section 2, equations (4), (5), (9), (10) and Proposition 1 with its proof in the appendix; locators refer to the Stanford research paper version of July 2007 marked as forthcoming in the journal.
