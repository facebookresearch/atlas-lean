# The affine variable change

Let `W` be a Weierstrass curve over a commutative ring `R`
and `C = (u, r, s, t)` a variable change. This is the ring map `A_W → A_{C • W}` of affine
coordinate rings sending `x` to `u² x' + r` and `y` to `u³ y' + u² s x' + t` (and the identity on
`R`), obtained by `AdjoinRoot.lift` from `WeierstrassCurve.affineVariableChange_eval`.
