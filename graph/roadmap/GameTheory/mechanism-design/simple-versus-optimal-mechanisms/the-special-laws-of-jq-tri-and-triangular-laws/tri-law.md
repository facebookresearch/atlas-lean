# Tri Law

The triangular law `Tri(v, q)`: for `v > 0` and `0 < q < 1`, this is the canonical measure
`SingleItemPricing.triLaw (triParam v q hv hq0 hq1)` with top value `v` and scale
`r = v * q / (1 - q)` (atom mass `q` at `v`); outside that domain it defaults to
`Measure.dirac v`.
