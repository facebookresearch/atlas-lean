# Clone size generating function

`cloneGF n β t s = a_t⁻¹ ∫₀ᵗ n_τ 𝒵_{t-τ}(s) dτ` with
`𝒵_u(s) = bdGF β u s` and `a_t = cloneMass n t`; its value is `0` when `a_t = 0`.

## Sources

- M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2, Eq. (9).
