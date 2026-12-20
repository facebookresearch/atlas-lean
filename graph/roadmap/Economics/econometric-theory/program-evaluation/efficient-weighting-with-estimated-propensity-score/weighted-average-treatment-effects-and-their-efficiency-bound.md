# Weighted average treatment effects: weighting by a series logit estimate of the propensity score

In the setting of [treatment effects under unconfoundedness](treatment-effects-under-unconfoundedness-and-weighting-estimators.md), with the sample, the series logit estimate $\hat p$ and Assumptions 2–5 of [the theorem for the average treatment effect](efficient-ate-estimation-with-estimated-propensity-score.md), let $g$ be a known measurable function with $|g|$ bounded and $E[g(X)] > 0$, and let $\hat\tau_{\mathrm{wate}}$ be the weighted weighting estimator with this $\hat p$. Put

$$
V_g = \frac{1}{E[g(X)]^2} E\Bigl[ g(X)^2 (\tau(X) - \tau_{\mathrm{wate}})^2 + \frac{g(X)^2}{p^*(X)} \sigma_1^2(X) + \frac{g(X)^2}{1 - p^*(X)} \sigma_0^2(X) \Bigr].
$$

**Theorem.** Under unconfoundedness and Assumptions 2–5, and if the event $M_N$ of that theorem has $P(M_N) \to 1$, as $N \to \infty$, $\hat\tau_{\mathrm{wate}} \to \tau_{\mathrm{wate}}$ in probability, and $\sqrt N (\hat\tau_{\mathrm{wate}} - \tau_{\mathrm{wate}})$ converges in distribution to $N(0, V_g)$.

This page states parts (i) and (ii) of the source's Theorem 3. The source's variance estimator, its efficiency bound for the weighted average effect and its corollary for the average effect on the treated are not stated here.

## Depends on

- [Weighting by a series logit estimate of the propensity score: asymptotic normality for the average treatment effect](efficient-ate-estimation-with-estimated-propensity-score.md)

## Proof depends on

- [Hahn's variance formula](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/hahn-variance/variance-aipw-score.md)
- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- K. Hirano, G. W. Imbens and G. Ridder, "Efficient estimation of average treatment effects using the estimated propensity score", *Econometrica* 71(4):1161–1189, 2003, <https://doi.org/10.1111/1468-0262.00442>: Section 4.2, Theorem 3.
