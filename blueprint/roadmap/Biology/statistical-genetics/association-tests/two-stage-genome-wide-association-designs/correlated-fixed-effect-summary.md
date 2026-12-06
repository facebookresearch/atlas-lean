# Fixed-effects meta-analysis of correlated estimates

For $k>0$ estimates $y$ and a
positive definite covariance matrix $\Sigma$, return the one-column GLS estimate with all-ones
design and the reciprocal total precision. The pair equals
$(\mathbf 1^\top\Sigma^{-1}y/d, d^{-1})$, where $d=\mathbf 1^\top\Sigma^{-1}\mathbf 1$.
`correlatedFixedEffectSummary_eq_rowSums` gives the formula and proves $d>0$;
`correlatedFixedEffectSummary_moments` identifies $d^{-1}$ as the estimator variance when the
coordinates are square-integrable with common mean and covariance $\Sigma$.
See Sul et al. (2013), Materials and Methods, “Accounting for covariance of effect size
estimates”, the unnumbered formulas following Equation (7).
