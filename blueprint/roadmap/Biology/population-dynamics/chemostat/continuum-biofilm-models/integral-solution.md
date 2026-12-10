# Integral Solution

`ContinuousRates L₀ T rM rS R D F` holds and, at each `(a, t)` in `rectangle L₀ T`,
with `F (a, t) = (c, J, x, s)`:
`c = a + ∫₀ᵗ ∫₀ᵃ growthFlux rM F α θ dα dθ`,
`J = 1 + ∫₀ᵗ growthFlux rM F a θ dθ`,
`xᵢ = f₀ a i + ∫₀ᵗ fractionRate rM R F a θ i dθ` for each `i`, and
`sⱼ = Sstar t j + ∫ₐ^L₀ ∫₀ᵇ substrateKernel rS D F α b t j dα db` for each `j`.
This has the form of the integral system (A11)–(A14) of Appendix A of J. Vincent,
A. Tenore, M. R. Mattei and L. Frunzo, Bull. Math. Biol. 86 (2024), 63, for zero
detachment and quasi-steady substrates, with all conversion terms, the nonlocal
gene-expression integral included, combined into one operator `R`.
The positive substrate sign corresponds to `-D S'' = rS`, no flux at zero, and
Dirichlet data at the moving surface.
