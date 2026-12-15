# Final susceptible fraction as a function of the first integral

For reals `σ₀` and `m`
with `σ₀ m < e^{-1}`, the value is `-(1/σ₀) W₀(-σ₀ m)`, where `W₀(u)` (for `u > -e^{-1}`) is
the principal real branch of the Lambert W function: the preimage `w > -1` of `u` under the
Lambert map `w ↦ w e^w` chosen from `MetaMathlibExt.existsUnique_lambertMap_preimage`. For
`σ₀ m ≥ e^{-1}` the value is set to `1/σ₀`. At `σ₀ = 0` the convention `x / 0 = 0` makes the
value `0`.

## Sources

- Ketcheson, J. Math. Biol. 83 (2021) 7, Section 2.1, Eq. (5).
