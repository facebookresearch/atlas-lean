# Simpson degree and number of neighbours

Let `i` be a vertex whose edge weights
`w_ij = W i j` are nonnegative and sum to `1`, let `κ_i = (∑_j w_ij²)⁻¹` be its Simpson degree, and
let `k_i = #{j | 0 < w_ij}` be its number of neighbours. Then

* `κ_i⁻¹ = ∑_{j, l} [j = l] w_ij w_il` is the probability that two neighbours, drawn independently
  with probability `w_ij` each, coincide;
* `κ_i ≤ k_i`;
* `κ_i = k_i` exactly when all edges at `i` have equal weight (`w_ij = w_il` whenever `0 < w_ij`
  and `0 < w_il`);
* and `κ_i < k_i` otherwise.

## Sources

- B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs", Nat. Commun. 10 (2019) 5107, Results, "Model", Eq. (1) and the text after it.
