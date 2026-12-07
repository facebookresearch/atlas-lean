# `L`-wise threshold

`lwiseThreshold n L p = n log n / (L (1 - exp (-D(P₀, P₁))))`, with `D(P₀, P₁)` the Chernoff
information `chernoffInformation (lwiseP0 L p) (lwiseP1 L p)`. Lean conventions:
`Real.log 0 = 0` and `x / 0 = 0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 5.
