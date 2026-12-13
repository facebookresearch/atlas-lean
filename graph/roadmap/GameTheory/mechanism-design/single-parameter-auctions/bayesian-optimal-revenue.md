# The Bayesian optimal revenue

For any finite family of measures `ν`, take the supremum
in `ℝ≥0∞` of `ENNReal.ofReal` of the total-payment integral under `Measure.pi ν` over mechanisms
in `IsBayesianAdmissible ν`. For probability marginals the integral is expected total payment;
a negative value contributes zero. No finite upper bound or maximizer is assumed. The allocation
is jointly measurable and feasible at every profile. Payments are jointly integrable, with an
integrable own-report slice at every nonnegative report. For almost every own type the truthful
report is at least as good as every nonnegative report, and truthful interim utility is nonnegative.

## Sources

- *Simple versus optimal mechanisms*, Unit 2, “Benchmarks as mechanisms”. This definition fixes the precise Bayesian class and integrability convention for the formal benchmark.
