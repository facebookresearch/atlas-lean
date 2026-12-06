# The projective Weierstrass curve is integral

For a Weierstrass curve `W` (of any
discriminant) over a domain `R` with unique factorization, in particular over a field, the scheme
`Proj S_W` is integral: `S_W` is a domain
(`WeierstrassCurve.Projective.isDomain_quotient_span_polynomial`) with the nonzero degree one
element `Y`. (B. Conrad, "Minimal models for elliptic curves", §2, p. 2: the special fiber is
irreducible and reduced; for the cubic `F`, J. S. Milne, *Elliptic Curves*, 2nd ed., Ch. II, §1,
equation (9), p. 45.) The
density of the affine chart over a field is
`WeierstrassCurve.isIntegral_isProper_dim_one_dense_affineChart`; geometric integrality is not
asserted here.
