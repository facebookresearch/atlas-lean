# Cpp Tail eq sampled

An identity of rational expressions, for all real `p`, `r`, `y`: the expression
`cppTail p r y`, under its hypotheses the tail of the Bernoulli-sampled coalescent point process,
has the algebraic shape `(r' - p') / ((1 - p') m ^ n - (1 - r'))` of `cppTail p r 1` with `p, r`
replaced by `p' = 1 - y (1 - p)` and `r' = 1 - y (1 - p) + r - p` and with `m = r / p`, the mean of
the original law, kept (not replaced by `r' / p'`). The numbers `p'`, `r'` need not be parameters
of an offspring law: `r' = 5 / 4` for `p = y = 1 / 2` and `r = 1`.
