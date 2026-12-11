# Group sizes without disease-induced death

Let `0 < P.mu` and `P.delta j = 0` for every
group `j`, let `r` be any prevalence map, and let `x` be a solution of `fieldOf P r` on `[0, ∞)`.
Then for every group `j` and every `t ≥ 0`,
`groupSize (x t) j = P.recruit j / P.mu + (groupSize (x 0) j - P.recruit j / P.mu) * exp (-(P.mu *
t))`.
In particular the group sizes do not depend on the PrEP fractions or on `r`.
