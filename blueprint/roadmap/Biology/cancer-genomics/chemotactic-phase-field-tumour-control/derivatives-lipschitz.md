# Lipschitz dependence of the tumour linearized and bilinearized states on the control

Under `Model.Assumptions`, for every `R` there is `K` such that for controls `u, u' ∈ U_R` with
strong solutions, directions `h, k ∈ L^∞(Q)²`, linearized solutions `(η, ξ, θ)` at `u` and
`(η', ξ', θ')` at `u'` in the direction `k`, and bilinearized solutions `(ν, ψ, ρ)` at `u` and
`(ν', ψ', ρ')` at `u'` in the directions `h, k`:
`‖(η - η', ξ - ξ', θ - θ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖k‖_{L²(Q)²}` and
`‖(ν - ν', ψ - ψ', ρ - ρ')‖_{L²(Q)³} ≤ K ‖u - u'‖_{L²(Q)²} ‖h‖_{L²(Q)²} ‖k‖_{L²(Q)²}`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 4.5 and 4.9, (4.65) and (4.104) (stated there in the norm of the space `𝒱` of (2.3), which bounds the `L²(Q)³` norm).
