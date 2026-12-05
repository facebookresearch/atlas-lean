# Impurity estimate of the error-free mutual exclusivity model

For row counts `c` of a
pattern of `n` genes,
`δ̂ = (∑_{k=1}^{n} (k - 1) cₖ) / ((n - 1) ∑_{k=1}^{n} cₖ)`: the fraction of impure alterations
among the `n - 1` non-exclusive genes of the nonempty rows. It equals the source's
`(∑_{k=1}^{n} k cₖ - N γ̂) / ((n - 1) N γ̂)`. In the degenerate cases `n ≤ 1` (no
non-exclusive gene) and `∑_{k=1}^{n} cₖ = 0` (no nonempty row) the denominator is `0` and, by
Lean's `x / 0 = 0`, the estimate is `0`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Parameter estimation in the model without errors".
