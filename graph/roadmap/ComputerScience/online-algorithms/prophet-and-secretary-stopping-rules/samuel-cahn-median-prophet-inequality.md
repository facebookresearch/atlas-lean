# Median threshold when the total excess is large

Let $X_1, \dots, X_n$ with $n \ge 1$ be independent, almost surely nonnegative, integrable random variables, observed in this order, and let $M = \max_i X_i$. Let $m \in \mathbb{R}$ satisfy $\Pr[M > m] \le 1/2$, as holds at any median $m$ of $M$, and let $\beta = \sum_i \mathbb{E}[(X_i - m)^+]$ be the sum of the expected positive excesses above $m$. If $\beta \ge m$, then the rule that accepts the first $X_i > m$, and collects $0$ if there is none, has expected [reward](../../../Probability/martingales/optimal-stopping/prophet-inequalities/single-threshold-reward.md) at least $\mathbb{E}[M]/2$.

## Remarks

If instead $\Pr[M < m] \le 1/2$ and $\beta \le m$, the rule that accepts the first $X_i \ge m$ also earns at least $\mathbb{E}[M]/2$ ([median threshold when the total excess is small](../../../Probability/martingales/optimal-stopping/prophet-inequalities/single-threshold-prophet-median-nonstric.md)). Both follow from the [payoff bound at an arbitrary cutoff](../../../Probability/martingales/optimal-stopping/prophet-inequalities/single-threshold-reward-cutoff-bound.md), which with the threshold $\mathbb{E}[M]/2$ gives the [single-threshold prophet inequality](../../../Probability/martingales/optimal-stopping/prophet-inequalities/prophet-inequality-with-a-single-threshold.md). The factor $1/2$ cannot be improved, by the [two-prize example](../../../Probability/martingales/optimal-stopping/prophet-inequalities/single-threshold-prophet-two-prize-sharp.md).

Correa et al. (§2, p. 64) obtain the half guarantee at half the expected maximum or at a cutoff with acceptance probability one half, if one exists. In their example, a sure $1$ is followed by $1/\varepsilon$ with probability $\varepsilon$ and $0$ otherwise ($0<\varepsilon<1$). The best stopping value is $1$; the expected maximum is $2-\varepsilon$, so their ratio tends to one half as $\varepsilon$ decreases to zero.

## Sources

- Ester Samuel-Cahn, "Comparison of Threshold Stop Rules and Maximum for Independent Nonnegative Random Variables", The Annals of Probability 12(4), 1984: p. 1213 (the rules $t(c)$, $s(c)$ and the tightness example) and p. 1214, (1.2) and Theorem 1.
- J. Correa, P. Foncea, R. Hoeksma, T. Oosterwijk and T. Vredeveld, "Recent Developments in Prophet Inequalities", ACM SIGecom Exchanges 17(1), 2018, §2, pp. 63-64: the bound $\mathbb{E}(X_r) \ge pT + (1 - p)(\mathbb{E}(\hat X) - T)$ for the first value above $T$, the two choices of $T$, and the two-variable tightness example. <https://www.sigecom.org/exchanges/volume_17/1/CORREA.pdf>
- T. Roughgarden, CS364A Algorithmic Game Theory, Lecture #6 "Simple Near-Optimal Auctions", Stanford University, 2013, Theorem 2.1 and (4)-(5), for the threshold rule accepting the first prize $\ge t$. <https://theory.stanford.edu/~tim/f13/l/l6.pdf>
