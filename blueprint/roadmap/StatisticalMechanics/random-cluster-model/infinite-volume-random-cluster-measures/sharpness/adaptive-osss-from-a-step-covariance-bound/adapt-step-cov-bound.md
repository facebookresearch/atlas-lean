# Adapt Step Cov Bound

The proposition that for every step `t < n`, over two independent uniform samples `U`, `V` of
 `[0, 1]^n`, the expectation of `|f(X_{t+1}) - f(X_t)|` on the event that the procedure has not
 stopped before step `t + 1` is at most `2` times `Lindeberg.cov μ f ω_{σ t}` times the probability
 of that event; here `X_s` is the configuration coded from `adaptWt U V (stopVal μ σ f U) s`,
 `ω_{σ t}` is the indicator that `σ t` is open, and `Lindeberg.cov μ f g` is
 `∑ f g μ - (∑ f μ) (∑ g μ)`, summed over configurations against the weight `μ`.
