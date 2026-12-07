# Clipping operator

`𝓕(x) = max lo (min x hi)`: when `lo ≤ hi`, `𝓕(x) = lo` for `x < lo`,
`x` for `lo ≤ x ≤ hi`, and `hi` for `x > hi`; for `lo > hi` it returns `lo`. The projection
formulas of the optimal controls apply it pointwise with the admissible bounds `lᵢ*`, `lᵢ**`.

## Sources

- S. Esmaili, M. R. Eslahchi, D. F. M. Torres, *Optimization* 73 (2024) 2745–2789, arXiv:2307.09574, Theorem 4.4, equation (89).
