# Herd-immunity threshold

`S_herd = γ / β`, which equals `1 / R₀`
(`herdImmunityThreshold_eq_inv`). Where `u = 1` on an open interval of `(0, ∞)`, a solution has
`I' = (β S - γ) I` there (`IsSolution.hasDerivAt_of_eqOn`); so for `β > 0` and `I > 0`, `I' > 0`
exactly when `S > S_herd`.

## Sources

- P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic final size?*, arXiv:2009.14648 (2020), Section 2, eq. (2).
