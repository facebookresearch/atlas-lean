# Epidemic inference and surveillance

Independent, square-integrable per-period errors `Y u` on a probability space, with
positive variances `v u`, accumulate into errors `Z t` whose variance is the sum of the first
`t` period variances. For `0 < s < t`, their covariance is the earlier cumulative variance,
and their population correlation is the square root of the ratio of cumulative variances.
This correlation is positive, and the two cumulative errors are dependent.

With constant positive period variance `v₀`, cumulative variance is `t * v₀`, consecutive
correlation at `t ≥ 2` is `sqrt ((t - 1) / t)`, and consecutive correlation tends to `1`.
Lean index `0` denotes the first reporting period: `Z t` sums indices `0, …, t - 1`.
Square integrability supplies finite second moments; no centering or identical-distribution
assumption is imposed. Population correlation is covariance divided by the product of
standard deviations. Positive horizons keep those standard deviations nonzero.

The dependence rules out treating cumulative errors as independent, identically distributed
errors. The source discusses overconfident parameter intervals and hidden lack of fit for
epidemic fits using that misspecified error model.

## Sources

- A. A. King, M. Domenech de Cellès, F. M. G. Magpantay and P. Rohani, "Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference to Ebola", Proceedings of the Royal Society B (2015), §2 and §5(b), https://doi.org/10.1098/rspb.2015.0347.
