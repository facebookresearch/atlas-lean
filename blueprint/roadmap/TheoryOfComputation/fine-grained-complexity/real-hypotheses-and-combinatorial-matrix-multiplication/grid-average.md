# Grid average

For `A : X → Y → NNReal` on finite types and `k, l : ℕ`,
the `(k,l)`-grid average is the average over all `k`-tuples `x : Fin k → X`
and `l`-tuples `y : Fin l → Y` of `∏ i, ∏ j, A (x i) (y j)`, i.e.
`𝔼_{x_1,…,x_k} 𝔼_{y_1,…,y_l} ∏_{i=1}^k ∏_{j=1}^l A(x_i,y_j)`. On nonempty
finite `X`, `Y` with `k, l ≥ 1` the divisor `|X|^k * |Y|^l` is nonzero, so
this is the genuine expectation; values on empty types or zero parameters are
junk outside the mathematical domain.
