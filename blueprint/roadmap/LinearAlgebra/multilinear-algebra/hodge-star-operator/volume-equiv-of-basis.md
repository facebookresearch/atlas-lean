# Volume Equiv Of Basis

The isomorphism `⋀^n V ≃ₗ[ℝ] ℝ` taking the value `1` on the wedge of all the vectors of an
orthonormal basis `b`, in order; `b` may be indexed by any finite linearly ordered type. Choosing it
fixes both an orientation and the scale, and gives Mathlib's `Δ = 1` for `exteriorPower.hodgeStar`.
When `ι = Fin (finrank ℝ V)`, composing it with `exteriorPower.ιMulti` gives `b.toBasis.det`, which
is `Orientation.volumeForm` for the orientation of `b`.
