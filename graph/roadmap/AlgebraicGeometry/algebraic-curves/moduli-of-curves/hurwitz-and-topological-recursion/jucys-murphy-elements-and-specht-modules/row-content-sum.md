# Row expression for the content sum

`rowContentSum μ` is $\frac{1}{2} \sum_{r} \mu_r (\mu_r - 2r - 1)$, where $r$ runs over
`Finset.range (μ.colLen 0)` (zero-based rows) and $\mu_r$ is `μ.rowLen r`, computed in `ℂ`.
All casts and subtraction in this formula are in `ℂ`.
