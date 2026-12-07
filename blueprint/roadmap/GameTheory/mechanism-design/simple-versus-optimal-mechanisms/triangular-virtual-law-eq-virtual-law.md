# The value-side and revenue-curve virtual laws agree

The pushforward of `triLaw θ` under
the value-side rule `triangularVirtualValue θ` is `RevenueCurveLaw.virtualLaw` of the raw revenue
curve of `triLaw θ`, the law of its right slope at a uniform quantile on `(0, 1]`. The proof
pushes the uniform law forward to `triLaw θ` by `quantilePrice`
(`map_quantilePrice_restrict_Ioc`); off the knot and `1`, the rule at the quantile price is the
right slope (`triangularVirtualValue_quantilePrice`).

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §§2.3 and 2.5, for the quantile-slope description and the triangular laws. The equality here identifies the two pushforward measures.
