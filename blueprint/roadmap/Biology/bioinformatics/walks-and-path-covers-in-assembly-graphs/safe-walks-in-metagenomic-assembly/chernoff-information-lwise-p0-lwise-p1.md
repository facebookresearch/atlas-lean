# Closed form of the Chernoff information of `P₀` and `P₁`

For `L ≥ 1` and
`0 < p < 1`, `chernoffInformation (lwiseP0 L p) (lwiseP1 L p)` equals
`-log (∑ i, C(L - 1, i) √(A i * B i))`, the sum over `i = 0, …, L - 1`, where
`A i = p ^ i (1 - p) ^ (L - i) + (1 - p) ^ i p ^ (L - i)` and
`B i = p ^ (i + 1) (1 - p) ^ (L - i - 1) + (1 - p) ^ (i + 1) p ^ (L - i - 1)`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 5, equation (16).
