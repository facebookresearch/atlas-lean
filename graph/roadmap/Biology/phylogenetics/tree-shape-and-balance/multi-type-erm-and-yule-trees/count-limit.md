# Limit of the typed counts per leaf

For propagation probabilities `q`, write `qᵢ(s)` for
the probability that a leaf of type `i` receives two new leaves whose types form the unordered
pair `s`, and `qᵢ(00)` and `qᵢ(01)` when `s` consists of two types `0`, respectively of the types
`0` and `1`. With `c₁ = 2 q₀(00) + q₀(01)`, `c₂ = 2 q₁(00) + q₁(01)` and `D = 2 - c₁ + c₂`, this
is the vector `v₁` whose coordinate for cherries of type `(0, s)` is `q₀(s) c₂ / (3 D)`, for
cherries of type `(1, s)` is `q₁(s) (2 - c₁) / (3 D)`, for pendants of type `(0, 0)` is
`c₁ c₂ / (6 D)`, for pendants of types `(0, 1)` and `(1, 0)` is `(2 - c₁) c₂ / (6 D)`, and for
pendants of type `(1, 1)` is `(2 - c₁) (2 - c₂) / (6 D)`.

## Sources

- L. Popovic and M. Rivas, *Topology and inference for Yule trees with multiple states*, Journal of Mathematical Biology 73 (2016), 1251–1291, https://doi.org/10.1007/s00285-016-0992-6; numbering of arXiv:1409.2957 (2014), *Topology and inference for multi-type Yule trees* (the version read), Theorem 2.6, p. 11, and the vector `v₁` in its proof, p. 12.
