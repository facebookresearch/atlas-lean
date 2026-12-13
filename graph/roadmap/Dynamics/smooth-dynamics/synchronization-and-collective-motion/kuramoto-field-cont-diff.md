# Smoothness of the finite-`N` Kuramoto model

For `N ≥ 2`, natural frequencies
`ω ∈ ℝ^N` and coupling strength `K ≥ 0`, the all-to-all Kuramoto vector field `kuramotoField`
is a `C^∞` (smooth autonomous) vector field on `ℝ^N`, and it descends to a smooth vector field
on the `N`-torus `(ℝ / 2πℤ)^N`: there is `F : (Fin N → Real.Angle) → (Fin N → ℝ)` with
`F (fun i => ↑(θ i)) = kuramotoField N ω K θ` for all `θ`, whose lift
`fun θ => F (fun i => ↑(θ i))` is `C^∞`.

## Sources

- Y. Kuramoto, "Self-entrainment of a population of coupled non-linear oscillators", Lecture Notes in Physics 39, Springer, 1975, pp. 420–422, https://doi.org/10.1007/BFb0013365.
- S. H. Strogatz, "From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators", Physica D 143 (2000), no. 1–4, 1–20, Section 2, Equation (2.1), https://doi.org/10.1016/S0167-2789%2800%2900094-4.
