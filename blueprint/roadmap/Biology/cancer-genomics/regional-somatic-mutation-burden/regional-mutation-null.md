# Regional Mutation Null

The regional mutation-count null measure, with predicted mean rate `μ`, rate variance `v`,
cohort scaling `C`, and candidate probability mass `q`. For `μ, v, C > 0` and `q ≥ 0`,
its negative-binomial shape is `μ ^ 2 / v` and success probability is
`1 / (1 + C * (v / μ) * q)`. At `q = 0` it is the point mass at zero.
