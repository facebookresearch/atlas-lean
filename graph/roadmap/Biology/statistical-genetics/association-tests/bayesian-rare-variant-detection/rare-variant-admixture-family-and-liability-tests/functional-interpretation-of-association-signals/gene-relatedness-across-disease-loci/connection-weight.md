# Connection Weight

The weight `-log (p / pf)` of a connected region with seed p-value `p` and threshold `pf`; the
same formula is used for all real `p` and `pf`, with Lean's conventions `x / 0 = 0`, `log 0 = 0` and
`log x = log |x|` for `x < 0`.
