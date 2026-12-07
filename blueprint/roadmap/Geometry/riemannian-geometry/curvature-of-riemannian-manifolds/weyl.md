# Weyl

The **Weyl tensor** of a 4-linear form `R` in an orthonormal basis `b`: `R - P ⊙ g`, where
`P = schouten R b`, `g = innerₗ V` and `⊙` is the Kulkarni–Nomizu product. It does not depend on
`b` (`AlgebraicCurvatureTensor.weyl_eq_weyl`). Only `n ≥ 3` is meaningful: for `n = 2` the
Schouten form is `0`, so this is `R`, and for `n ≤ 1` it is junk.
