# Weak form of the Fokker–Planck operator

For a test function `ψ` of class `C²` with
compact support, a function `p` of class `C²` and a drift `b` of class `C¹`,
`∫ ψ · fokkerPlanckOp D b p = ∫ (D Δψ + ⟨b, ∇ψ⟩) p`, where `Δψ = div ∇ψ`: the Fokker–Planck
operator is the formal adjoint of `ψ ↦ D Δψ + ⟨b, ∇ψ⟩`.

## Sources

- derived here by integrating by parts twice (`integral_mul_pderiv_eq_neg`). Compare the weak formulation of the Fokker–Planck equation in Cardaliaguet, *Notes on Mean Field Games*, version of 27 September 2013, Definition 3.2 (with `D = 1`), whose drift sign, that of his stochastic differential equation (11), is the one used here; his equation (10) writes the drift with the opposite sign.
