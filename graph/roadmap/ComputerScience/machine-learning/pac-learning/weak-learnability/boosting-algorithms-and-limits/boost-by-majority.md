# Boost-by-majority

Freund's boost-by-majority algorithm converts any weak learner with advantage gamma into a strong learner with error epsilon using order gamma to the minus two times log of one over epsilon weak hypotheses, combined by an unweighted majority vote.

**Theorem (Freund, 1995).** Let $0 < \gamma < 1/2$ and $0 < \varepsilon < 1/2$. Suppose a weak learner, given any distribution $D'$ on a finite labeled sample (or on the instance space) over which it is called, returns a hypothesis $h$ with $\Pr_{D'}[h(x) \ne c(x)] \le 1/2 - \gamma$. Then boost-by-majority, run for $k = \lceil \frac{1}{2\gamma^2}\ln\frac{1}{\varepsilon} \rceil$ rounds (made odd) with the distributions it constructs, outputs the unweighted majority vote $h_{\mathrm{maj}} = \mathrm{sign}\bigl(\sum_{t=1}^k h_t\bigr)$ (no ties occur since $k$ is odd) whose error with respect to the original distribution is at most $\varepsilon$. When the booster has access only to examples, the same guarantee holds with probability $1 - \delta$ using a number of examples polynomial in $1/\gamma$, $\log(1/\varepsilon)$ and $\log(1/\delta)$ times the weak learner's sample requirement.

## Expansion

The analysis is a chip game: each example is a chip on the integer line that moves right when the current weak hypothesis is correct on it and left otherwise; the majority vote errs on an example exactly when its chip ends at a nonpositive position. The booster weights each chip at round $t$ by the probability, under independent biased coin flips with success probability $1/2 + \gamma$ for the remaining $k - t$ rounds, that a single extra step decides the final outcome (binomial weights). Choosing these weights is optimal in the chip game, and the potential, the expected final loss under the biased-coin model, does not increase from round to round under any weak hypothesis with advantage $\gamma$. Its initial value is the binomial tail $\Pr[\mathrm{Bin}(k, 1/2 + \gamma) \le k/2] \le e^{-2\gamma^2k} \le \varepsilon$ for the stated $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- The weak learning assumption with advantage $\gamma$ under booster-chosen distributions.
- The chip game, binomial weighting, and the non-increasing potential.
- Hoeffding's bound on the binomial tail.

## Depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Proof depends on

- [Weak learnability implies PAC learnability via boosting](../../../generalization-bounds-and-concentration/weak-learnability-implies-pac-learnability-via-boosting.md)

## Sources

- Y. Freund, "Boosting a weak learning algorithm by majority", Information and Computation 121(2) (1995), 256–285, [doi:10.1006/inco.1995.1136](https://doi.org/10.1006/inco.1995.1136) (main theorem on boost-by-majority).
