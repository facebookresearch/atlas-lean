# One-time marginals of the birth–death embedding

**One-time marginals of the birth–death embedding** (the consequence at a single time of the
embedding of Athreya–Ney 1972, ch. III, §6, and Cardona-Tobón–Palau 2026, Lemma 3.1). For
`0 < p < 1`, `0 < r ≤ 1`, `p ≠ r`, the generation size `Z_n` of the `(p, r)`-linear-fractional
Galton–Watson process started from one individual has, at every generation `n`, Kendall's law at
time `n` of the linear birth–death process started from one individual with birth rate
`λ = (1 - p) (log p - log r) / (p - r)` and death rate `μ = (1 - r) (log p - log r) / (p - r)`.
The embedding itself, that `(Z_n)` is the birth–death process observed at integer times (the same
transition laws from every population size, and so the same joint laws at several times), is not
stated here: `MathlibExt.Probability.LinearBirthDeath` gives the birth–death laws only from one
individual and at one time, without a path space (as `GaltonWatson.law` describes the
Galton–Watson process by its generation laws).
