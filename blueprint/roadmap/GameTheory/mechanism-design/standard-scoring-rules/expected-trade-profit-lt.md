# One-shot strict best response in the LMSR

For liquidity `b > 0`, a risk-neutral trader
with belief `p` facing shares `q` earns strictly more in expectation by moving the shares to any
`qs` whose prices are `p` than to any `q'` whose prices are not. Such a `qs` exists exactly when
`p` is positive (`lmsrPrice_mul_log`, `lmsrPrice_pos`).
