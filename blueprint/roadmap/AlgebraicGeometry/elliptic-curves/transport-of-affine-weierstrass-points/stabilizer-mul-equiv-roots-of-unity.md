# Variable changes fixing a short Weierstrass curve

Let `F` be a field with `2 ≠ 0` and
`3 ≠ 0`, and let `W : y² = x³ + a x + b` be an elliptic curve over `F` in short normal form. Then
`C ↦ u` is an isomorphism of the group of variable changes `C = (u, r, s, t)` fixing `W` onto the
group `μₙ(F)` of `n`-th roots of unity in `F`, where `n = 6` if `j(W) = 0`, `n = 4` if
`j(W) = 1728`, and `n = 2`, so `μ₂ = {±1}`, otherwise (`WeierstrassCurve.stabilizerRootIndex`).
