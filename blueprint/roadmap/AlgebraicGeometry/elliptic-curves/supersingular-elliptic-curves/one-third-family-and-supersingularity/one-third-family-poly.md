# Homogeneous one-third polynomial

For a prime `p`, `oneThirdFamilyPoly p` is the
homogeneous polynomial $F_λ = wy^2 + λwxy + λ^2w^2y - x^3$ in `MvPolynomial (Fin 3)`
over `Polynomial (ZMod p)`, with $w = X 0$, $x = X 1$, $y = X 2$ and $λ = Polynomial.X$.
It is the homogenization in $w$ of the affine Deuring curve
`WeierstrassCurve.deuringCurve λ (λ ^ 2)` (see
`MetaMathlibExt.oneThirdFamily_Δ_isElliptic_j` for its discriminant and smooth locus).
