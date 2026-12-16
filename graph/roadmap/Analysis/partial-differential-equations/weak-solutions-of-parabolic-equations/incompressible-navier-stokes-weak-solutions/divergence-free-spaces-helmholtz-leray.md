# Divergence-free Sobolev spaces and the Helmholtz–Leray projection

For a bounded open Lipschitz set `U ⊆ ℝⁿ`, `n = 2` or `3`, `H` is precisely the `L²` closure
of the smooth compactly supported divergence-free test fields. It is Hilbert with the
velocity integral as inner product, and `helmholtzLerayProjection` is its orthogonal
projection, giving the complementary decomposition `L² = H ⊕ Hᗮ`.

The Sobolev closure `V` is realized isometrically by its weak gradients as a closed
subspace of `GradientL2 U`. Its injective bounded linear velocity map `J` has graph exactly
the closure of `testVelocityGraphs U` in the product `L²` topology, which is convergence
of both velocities and gradients in `L²`, hence the `H¹₀` closure. Its inner product is
the gradient integral. The range of `J` consists exactly of the divergence-free fields
whose components satisfy `MemH10On`. The space `H` consists exactly of weakly divergence-free
fields with zero normal component, and `Hᗮ` consists exactly of weak gradients of `H¹(U)`
scalar functions.

Here the normal trace is expressed by `HasZeroNormalComponentOn`: the weak Green identity
against all globally smooth compactly supported scalar tests. For `L²` fields with
`L²` weak divergence on a Lipschitz set, this is the vanishing normal trace in
`H⁻¹ᐟ²(∂U)`. All fields and derivatives are interpreted modulo equality almost everywhere
on `U`; matrix entries are `∂ⱼuᵢ`. No connectedness or pressure normalization is imposed.

## Sources

- R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001, Chapter I, §1.4, Theorems 1.4–1.6, pp. 15–19, https://doi.org/10.1090/chel/343.
