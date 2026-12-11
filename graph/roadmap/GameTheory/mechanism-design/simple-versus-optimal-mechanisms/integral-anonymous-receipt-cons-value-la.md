# The expected receipt with a special buyer and curve buyers

Let `n + 1` independent
buyers have probability laws on `ℝ`: buyer `0` an arbitrary probability law `μ₀`, and buyer
`i + 1` the law `valueLaw (r i)` of a curve `r i` continuous and concave on `[0, 1]` with
`r i 0 ≥ 0`. At every real common price `p`, ties accepting, the expected receipt is
`p * (1 - μ₀((-∞, p)) * ∏ i, (1 - sellQuantile (r i) p))`: buyer `i + 1` accepts `p` with
probability `sellQuantile (r i) p`, the largest `q ∈ [0, 1]` with `p q ≤ r i q`. The special law
enters only through its mass strictly below `p`; it may have atoms, including one at `p`.

Derivation: `expectedAnonymousRevenue_eq` gives the product of strict refusal probabilities;
`valueLaw_real_Iio` identifies each ordinary factor. No equal-revenue form for `μ₀` is needed.
