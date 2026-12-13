# Carathéodory solution of the resistance model

`IsSolution p u S₀ R₀ S R` holds when
`S` and `R` are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`S(t) = S₀ + ∫₀ᵗ fieldS p (u s) (S s) (R s) ds` and
`R(t) = R₀ + ∫₀ᵗ fieldR p (u s) (S s) (R s) ds`.
The integrals are Bochner integrals, which are `0` for non-integrable integrands, and the values
of `S` and `R` for `t < 0` are unconstrained.

## Sources

- J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Eqs. (A1)–(A2) with the initial condition of Appendix, Theorem 1.
