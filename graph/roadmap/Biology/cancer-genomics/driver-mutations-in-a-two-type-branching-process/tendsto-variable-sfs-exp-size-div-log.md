# Singletons in a sample of the exponentially growing coalescent (Theorem 2, `m = 1`)

Let
`K` be Kingman holding times, each measurable, of a sample of `n ≥ 2` individuals under a
probability measure `μ`, and let `0 < γ` and `0 < ν`. For the population size `N e^{-γ t}` at
time `t` before the present and neutral mutations at rate `ν` per lineage, the expected number
`E η_{n,1} = variableSFS (2 N ν) n (fun k ↦ E[growthTimes K (γ N) k]) 1` of sites at which
exactly one of the `n` sampled individuals carries the mutant base (time in units of `N`, as in
the module documentation), divided by `(n ν / γ) log (N γ)`, tends to `1` as `N → ∞`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Theorem 2 (Eq. (5), `m = 1`), and Section 3 (Theorem 8, the time change to Kingman's coalescent); R. C. Griffiths and S. Tavaré, Stoch. Models 14 (1998) (the expected spectrum).
