# Families of stable `n`-marked curves of genus `g`

Over a scheme `S`, a flat, proper,
locally finitely presented morphism `π : X ⟶ S` with `n` sections `σ₁, …, σₙ` such that for every
algebraically closed field `Ω` and every `Ω`-point `s : Spec Ω ⟶ S`, the geometric fibre
`X_s` with the induced points `σ_i(s)` is a stable `n`-marked curve of genus `g`
(`IsStableMarkedCurve`).

## Sources

- Knudsen (1983), §1, Definition 1.1; Deligne and Mumford (1969), §1, Definition 1.1, for `n = 0`. Both ask for a proper flat morphism; local finite presentation follows the planned page. `MarkedCurveStabilization.MarkedFamily` is a parallel model of marked nodal families, with `H⁰ = k` and smoothness along the sections in place of reduced fibres and no per-component condition, and `MarkedCurveStabilization.IsStable` is its stability test by finite automorphism groups of the geometric fibres; neither is identified with this definition here.
