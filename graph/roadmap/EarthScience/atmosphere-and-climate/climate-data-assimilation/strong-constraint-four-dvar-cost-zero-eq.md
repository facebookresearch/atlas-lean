# Strong-constraint 4D-Var with one observation time is 3D-Var

With `K = 0` and a linear
observation operator, `H 0 x = Hm *ᵥ x` for a matrix `Hm`, every `J` satisfying the defining
equation of the strong-constraint 4D-Var cost (`strongConstraintFourDVarCost`) equals the
3D-Var cost: `J x₀ = MathlibExt.LinearAlgebra.ThreeDVar.Cost B (R 0) Hm xb (y 0) x₀` for every
`x₀`.

## Sources

- O. Talagrand and P. Courtier (1987), Section 2, https://doi.org/10.1002/qj.49711347812; K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3, https://doi.org/10.1007/978-3-319-20325-6; M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2, https://doi.org/10.1137/1.9781611974546.
