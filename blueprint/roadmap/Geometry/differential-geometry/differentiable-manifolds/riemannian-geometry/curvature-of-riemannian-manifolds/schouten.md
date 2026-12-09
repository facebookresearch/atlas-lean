# Schouten

The **Schouten form** of a 4-linear form `R` on a real inner product space of dimension `n`, in
an orthonormal basis `b`: the bilinear form `(n - 2)⁻¹ (Ric - S / (2 (n - 1)) g)`, where
`Ric = ricciForm R b`, `S = scalarContraction R b` and `g = innerₗ V`. It does not depend on `b`
(`AlgebraicCurvatureTensor.schouten_eq_schouten`). Only `n ≥ 3` is meaningful: for `n = 2` the
convention `0⁻¹ = 0` makes it `0`, and for `n ≤ 1` it is junk.
