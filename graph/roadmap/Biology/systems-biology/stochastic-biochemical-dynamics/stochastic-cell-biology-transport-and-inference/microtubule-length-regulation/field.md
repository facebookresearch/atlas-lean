# Field

The nondimensional mean-field vector field. A state is `(ℓ, g)` with `g 0 = g⁺` and `g 1 = g⁻`;
the field sends it to `(ℓ', g')` with
`ℓ' = (growth 0 * g 0 + growth 1 * g 1) * (tubulin - count * ℓ) / (halfSaturation + tubulin - count * ℓ) - (shrink 0 * (1 - g 0) + shrink 1 * (1 - g 1)) * ψ (max ℓ 0 / (shrink 0 * log 2))`
and
`g' i = (1 - g i) * rescue i - g i * max minimumCatastrophe (catastrophe i + strength * φ (max ℓ 0))`.
The critical length is `shrink 0 * log 2`, since `rescue 0 = 1`. Clamping shape-function arguments
at zero extends their nonnegative domains to the ambient real state space. On the physical box this
is exactly the system (5) of Definition 3.2 of Nelson, Rolls, Ciocanel and McKinley, Bulletin of
Mathematical Biology 86 (2024), 58, after the scaling described for `Parameters`. The common
catastrophe floor is scaled by the plus-end rescue rate; the minus-end rescue rate remains in its
equation.
