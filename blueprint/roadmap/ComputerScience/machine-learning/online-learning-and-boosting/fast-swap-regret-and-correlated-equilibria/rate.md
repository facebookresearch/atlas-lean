# Thread learning rate

The source initiates each run of thread `k` as MWU
with parameters `H`, `n` and meta-day width `H^{k-1} B` (Algorithm 2), tuned to
`η = √(log n / H) / (H^{k-1} B)` (Lemma 2.4 with `H` rounds and payoff bound
`H^{k-1} B`); here `H^{k-1}` is `metaLength k`.
