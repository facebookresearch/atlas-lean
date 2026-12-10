# Holding Form

The seven length coefficients of equation (2) for paired samples. `a,b` are the probabilities
that the daughter pairs do not coalesce before their splits at times `t,s`; `n,m` are the mean
ages conditional on coalescence in the respective daughter. For the panmictic ancestor started
with four lineages, `h k = E[T₄ₖ]` is the mean time spent at `k` lineages. All times are in
generations. Put `H = 2h₂+3h₃`, with `hₖ = h k`. The four entries are:

* `p10`: `2(1−a)n + 2a(t+h₄) + a(4−b)H/9 − ah₂/3`;
* `p20`: `(1−a)(t+h₄−n) + (5−4a−b+ab)H/18 + (a−b)h₂/6`;
* `p11`: `2abH/9`;
* `p21`: `b(1−a)H/9 + bh₂/3`.

Exchange `(a,t,n)` with `(b,s,m)` in `p10`, `p20`, `p21` to obtain `p01`, `p02`, `p12`,
respectively, without changing `h`. At common mutation rate `μ`, multiply these coefficients by
`μ` to get the first-order terms: the paper uses `μt, μs, μn, μm` and `τₖ = μhₖ`. The coefficients
are not exact finite-rate probabilities.
