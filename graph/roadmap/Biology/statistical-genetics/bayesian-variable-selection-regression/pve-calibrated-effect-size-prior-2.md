# Pve calibrated effect size prior

The independent Gaussian effect prior with effect-scale variance $\sigma_a^2$ has expected
relative genetic variance $\sigma_a^2 S$, where $S$ is the included variance
(`includedVariance X γ`). Calibrating its ratio to total expected variance by $h \in (0,1)$ gives
effect-scale variance $\frac{h}{1-h}\cdot\frac{1}{S}$.
An independent uniform prior on $h$ induces this conditional effect-scale prior,
with smaller per-effect variance when total included covariate variance increases.
The odds $h/(1-h)$ have density $z \mapsto (1+z)^{-2}$ on the positive half-line, survival
probability $(1+t)^{-1}$ for $t \ge 0$, and infinite first moment.

The sample size and residual precision are positive. The calibration and model
prior are restricted to positive total included variance; this excludes empty
models and models whose included covariates all have zero variance. Covariates
are centered but need not be orthogonal. The uniform parameter is the ratio of
expected variances, not the expectation of actual PVE. The source's description
of the induced PVE prior as roughly flat is qualitative, without a stated error
bound; the exact uniform-law conclusion below concerns the calibrated proxy.

## Sources

- Y. Guan and M. Stephens, “Bayesian variable selection regression for genome-wide association studies and other large-scale problems”, The Annals of Applied Statistics 5 (2011), 1780–1815, https://doi.org/10.1214/11-AOAS455, §2.1, equations (2.9)–(2.13), and §3.2.
