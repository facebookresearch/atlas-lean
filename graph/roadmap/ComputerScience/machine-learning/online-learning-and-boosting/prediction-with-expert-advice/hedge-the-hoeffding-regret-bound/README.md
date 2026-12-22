# Hedge: the Hoeffding regret bound

- [A round costs weight in proportion to the algorithm's loss, up to $\eta^2 / 8$](total-update-le-hoeffding.md)
- [Total weight bound for the Hedge algorithm](total-weights-le-hoeffding.md)
- [The Hoeffding regret bound for Hedge](alg-loss-le-hoeffding.md)
- [Hoeffding Bound](hoeffding-bound.md)
- [A lower bound for the Hoeffding bound](sqrt-le-hoeffding-bound.md)
- [The tuned rate attains the lower bound](hoeffding-bound-tuned.md)
- [The sharp tuned bound for Hedge](regret-le-sqrt-half.md)
- [Normalize Loss](normalize-loss.md)
- [Hedge run on normalized costs, paid in the original costs](alg-cost.md)
- [Round Loss affine](round-loss-affine.md)
- [Total pos](total-pos.md)
- [Rescaling identity for the algorithm](alg-cost-eq-alg-loss-normalize.md)
- [Rescaling identity for an expert](expert-loss-eq-expert-loss-normalize.md)
- [Bounded map normalize Loss](bounded-map-normalize-loss.md)
- [Regret for costs in `(a, b)`](cost-regret-le.md)
- [The tuned bound for costs in `(a, b)`](cost-regret-le-sqrt-half.md)
- [Round Loss const](round-loss-const.md)
- [The degenerate interval `a = b`](alg-cost-eq-expert-loss-of-forall-eq.md)
- [Constant losses give zero regret exactly](alg-loss-eq-expert-loss-of-const.md)
- [Hedge run on gains in `(a, b)`, measured as gain](alg-gain.md)
- [Expert Loss map neg](expert-loss-map-neg.md)
- [Regret for gains in `(a, b)`](gain-regret-le.md)
- [The tuned bound for gains in `(a, b)`](gain-regret-le-sqrt-half.md)
- [The probability of a sequence of draws](draw-prob.md)
- [Draw Prob nonneg](draw-prob-nonneg.md)
- [Draw probabilities form a probability distribution](sum-draw-prob.md)
- [The realized loss of a sequence of draws](draw-loss.md)
- [Loss](loss.md)
- [Two rounds with a perfect expert](regret-eq.md)
- [Regret le](regret-le.md)
- [No pathwise guarantee for one random draw](realized-gt.md)

## Time-varying learning rates and small losses

Cesa-Bianchi and Lugosi's exponentially weighted average forecaster predicts a weighted mean of the experts'
predictions for any convex loss. With learning rates that decrease like $1/\sqrt{t}$ its regret bound holds for every
horizon at once, and with a rate tuned to the best expert's loss its regret is small when that loss is small.

- [Exponentially weighted average forecaster with time-varying learning rates](exponentially-weighted-average-forecaster.md)
- [Log-ratio of exponential sums at two rates](log-ratio-of-exponential-sums-at-two-rates.md)
- [Regret of the exponentially weighted average forecaster with rates $\sqrt{8 \ln N / t}$](regret-of-the-exponentially-weighted-forecaster-with-time-varying-rates.md)
- [Loss bound of the exponentially weighted average forecaster in terms of the best expert's loss](loss-bound-of-the-exponentially-weighted-forecaster-in-terms-of-the-best-loss.md)
- [Regret of the exponentially weighted average forecaster tuned to the best expert's loss](regret-of-the-exponentially-weighted-forecaster-tuned-to-the-best-loss.md)
