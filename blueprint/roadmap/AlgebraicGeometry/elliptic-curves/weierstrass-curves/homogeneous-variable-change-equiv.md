# The homogeneous coordinate rings of `W` and `C • W`

For a Weierstrass curve `W` over a
commutative ring `R` and a variable change `C = (u, r, s, t)`, this is the `R`-algebra
isomorphism `S_W = R[X, Y, Z] / (F_W) ≃ S_{C • W} = R[X, Y, Z] / (F_{C • W})` sending the class
of `p(X, Y, Z)` to the class of `p(u² X + r Z, u³ Y + u² s X + t Z, Z)`; its inverse is the map
induced in the same way by `C⁻¹`, using `C⁻¹ • (C • W) = W`. It preserves degrees
(`WeierstrassCurve.homogeneousVariableChangeAux_mem`).
