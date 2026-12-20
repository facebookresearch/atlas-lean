# Deterministic forecasters have calibration error at least 1/4 against an adaptive adversary

Against the adversary that sets the outcome to $1$ exactly when the current forecast is at most $1/2$, every sequence of real forecasts has calibration score at least $1/4$, with equality exactly when every forecast is $1/2$.

Let $t \ge 1$, let $f_1, \ldots, f_t \in \mathbb{R}$ be forecasts, and let the outcomes be chosen by the [threshold adversary](threshold-outcome.md): $X_s = 1$ if $f_s \le 1/2$ and $X_s = 0$ otherwise. The [calibration score for real forecasts](real-calibration-score.md) is

$$
C_t = \sum_{p} \big(\rho_t(p) - p\big)^2\,\frac{n_t(p)}{t},
$$

summing over the distinct forecast values $p$ among $f_1, \ldots, f_t$, where $n_t(p)$ is the number of rounds with forecast $p$ and $\rho_t(p)$ the fraction of them with outcome $1$. Then $C_t \ge 1/4$, and $C_t = 1/4$ exactly when $f_s = 1/2$ for every $s$.

The forecasts need not lie in $[0, 1]$, and the statement holds for every forecast sequence. In particular, let a deterministic forecasting rule $f$ map each finite binary history to a forecast, and let the adaptive adversary see each forecast $f_s = f(X_1, \ldots, X_{s-1})$ before setting $X_s$ by the threshold. Then the rule's calibration score after $t$ rounds is at least $1/4$.

## Proof sketch

A forecast value $p \le 1/2$ is always followed by outcome $1$, so $\rho_t(p) = 1$ and $(\rho_t(p) - p)^2 = (1-p)^2 \ge 1/4$, with equality only at $p = 1/2$. A forecast value $p > 1/2$ is always followed by outcome $0$, so $(\rho_t(p) - p)^2 = p^2 > 1/4$. The weights $n_t(p)/t$ sum to $1$, so $C_t \ge 1/4$.

## Remarks

On the grid $\{0, 1/k, \ldots, 1\}$ the score above [agrees with the grid calibration score](real-calibration-score-eq-calibration-sc.md). Against the adversary that sets the outcome to $1$ exactly when the forecast is strictly below $1/2$ ([strict threshold adversary](strict-threshold-outcome.md)), the [bucketed $\ell_1$ calibration error](l1-calibration-error.md) is [at least $1/2$](half-le-l1-calibration-error-strict-thre.md). Against an adversary that sees each outcome's history but not the current randomization, randomized forecasting succeeds: for each $\varepsilon > 0$ there are a grid and a randomized forecaster whose grid score is below $\varepsilon$ with probability greater than $1 - \varepsilon$ for all large $t$ ([asymptotic calibration](../../../../GameTheory/noncooperative-games/adaptive-heuristics/exists-calibrated-forecast.md)).

## Sources

- Dean P. Foster and Rakesh V. Vohra, "Asymptotic calibration", Biometrika 85(2), 1998, Sections 2 and 3.
