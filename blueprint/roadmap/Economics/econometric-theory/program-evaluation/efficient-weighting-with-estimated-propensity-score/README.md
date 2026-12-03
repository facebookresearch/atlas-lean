# Efficient estimation of treatment effects by weighting with an estimated propensity score

Under unconfoundedness and overlap, weighting the observed outcomes by the inverse of a series logit estimate of the propensity score, rather than by the true propensity score, gives an estimator of the average treatment effect that is asymptotically normal with variance

$$
E[(\tau(X) - \tau^*)^2 + \sigma_1^2(X)/p^*(X) + \sigma_0^2(X)/(1 - p^*(X))],
$$

the variance of the efficient influence function, and the same weighting gives asymptotically normal estimators of weighted average treatment effects. The source's efficiency-bound statements are not stated here.

## Idea

Knowing the propensity score is information in the form of conditional moment restrictions $E[T - p^*(X) \mid X] = 0$, and estimating the score nonparametrically uses that information, much as adding moments improves a GMM estimator. The estimated weights subtract the projection of the true-weights influence function on the treatment residual $T - p^*(X)$, which removes the excess variance of the true-weights estimator; the result is the efficient influence function. With propensity-score weights, the average effect on the treated is a weighted average effect, which places it in the same framework.

## Statements

- [Weighting by a series logit estimate of the propensity score: asymptotic normality for the average treatment effect](efficient-ate-estimation-with-estimated-propensity-score.md)
- [Treatment effects under unconfoundedness and weighting estimators](treatment-effects-under-unconfoundedness-and-weighting-estimators.md): the estimands, assumptions and estimators
- [Variance of the efficient influence function for the average treatment effect](variance-of-the-efficient-influence-function-for-the-ate.md)
- [The average effect on the treated is the weighted average effect with propensity weights](average-effect-on-the-treated-as-a-weighted-average-effect.md)
- [Weighted average treatment effects: weighting by a series logit estimate of the propensity score](weighted-average-treatment-effects-and-their-efficiency-bound.md)
- [True versus estimated weights for a mean with outcomes missing at random](true-versus-estimated-weights-for-a-mean-with-missing-outcomes.md)

## Sources

- K. Hirano, G. W. Imbens and G. Ridder, "Efficient estimation of average treatment effects using the estimated propensity score", *Econometrica* 71(4):1161–1189, 2003, <https://doi.org/10.1111/1468-0262.00442>, Sections 2–4 and Appendices A–B.
