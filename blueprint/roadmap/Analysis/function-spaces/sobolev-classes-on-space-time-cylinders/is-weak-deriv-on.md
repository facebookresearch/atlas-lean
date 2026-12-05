# Weak derivative of order `m` on a set

For a multi-index `m = (m₀, …, m_{n-1})` of
order `|m| = m₀ + ⋯ + m_{n-1}`, `g` is a weak derivative `D^m f` of `f` on `U` when `f` and `g`
are locally integrable on `U` (`LocallyIntegrableOn`: integrable on a neighbourhood within `U` of
each point of `U`) and `∫_U f D^m ψ = (-1)^{|m|} ∫_U g ψ` for every `ψ ∈ C_c^∞(U)`
(`IsTestFunctionOn`), with `D^m ψ` the classical mixed partial derivative (`mixedDeriv`).

## Sources

- M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section 2 (the Sobolev spaces `W^{k,p}(Ω)` and `H^m(Ω) = W^{m,2}(Ω)`).
