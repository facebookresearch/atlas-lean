# Wave neutral modes and their crossing need three components

Let `J` be the Jacobian of the
kinetics at a homogeneous equilibrium `P` that is stable without diffusion (`J` is Hurwitz), and
let the Fourier mode with `|k|² = μ > 0` evolve under `J - μ D` for a diagonal diffusion matrix
`D ≥ 0`.

(i) For two components, `D = diag(d_u, d_v)` with `d_u, d_v ≥ 0` and `μ = k²` with `k ≠ 0`, the
matrix `J - μ D` (`modeMatrix J d_u d_v k`) has neither a pair `±iω`, `ω ≠ 0`, of eigenvalues
(a wave neutral mode) nor a nonreal pair of eigenvalues with positive real part (a wave
instability).

(ii) For three components, if there are indices `i₁ < i₂` with `J i₁ i₁ + J i₂ i₂ > 0` and
principal minor `det J[{i₁, i₂}] > 0`, then there are diffusion rates `D₁, D₂, D₃ ≥ 0`, of the form
`D_{i₁} = D_{i₂} = 0 < D_{i₃}` with `i₃` the remaining index, and `μ* > 0` such that
`J - μ* D` has eigenvalues `±iω` with `ω ≠ 0`, and there are `μ > μ*` arbitrarily close to `μ*`
at which `J - μ D` has a nonreal pair of eigenvalues with positive real part.

(iii) Hence three is the minimal number of components for a wave instability: three is the least
`n` for which some Hurwitz `n × n` Jacobian, some diagonal `D ≥ 0` and some `μ > 0` make
`J - μ D` have a nonreal pair of eigenvalues with positive real part. (No such `J` exists for
`n ≤ 1`, where every eigenvalue is real, nor for `n = 2` by (i); for `n = 3`, (ii) applies for
instance to `J = [[1, 0, 1], [0, 2, 1], [8, -27, -6]]`, whose characteristic polynomial is
`(z + 1)³`, with `i₁, i₂` the first two indices.)

## Sources

- E. Villar-Sepúlveda and A. R. Champneys, "General conditions for Turing and wave instabilities in reaction–diffusion systems", J. Math. Biol. 86 (2023), 39, Section 3, Lemmas 8–11 and Proposition 1, https://doi.org/10.1007/s00285-023-01870-3.
