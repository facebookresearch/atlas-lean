# Mode Matrix

For a real two-population weight matrix `A`, gains `g` and scale `ε`, the first-mode
matrix is `modeMatrix A g ε = (ε * π²) • D - A`, where `D` is diagonal with entries
`(g a)⁻¹`. This formula accepts all real gains, with `0⁻¹ = 0`. In the firing-rate model
both gains are strictly positive and `ε = 1/√N` for `N > 0`; `ε = 0` gives `-A`.

## Sources

- Ebsch and Rosenbaum (2020), Eq. (15), <https://doi.org/10.1186/s13408-020-00085-w>.
