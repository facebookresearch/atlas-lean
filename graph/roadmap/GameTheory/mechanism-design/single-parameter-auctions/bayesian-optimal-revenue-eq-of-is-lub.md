# Bayesian Optimal Revenue eq of is LUB

For a finite family of marginal measures `ν`, suppose `w : ℝ` is the least upper bound
of the signed total-payment integrals under `Measure.pi ν` of all `IsBayesianAdmissible ν`
mechanisms. Then `bayesianOptimalRevenue ν = ENNReal.ofReal w`. For probability marginals these
integrals are expected revenues; no mechanism is required to attain `w`.
