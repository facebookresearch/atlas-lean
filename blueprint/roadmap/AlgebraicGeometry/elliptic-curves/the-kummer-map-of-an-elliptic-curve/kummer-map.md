# Kummer Map

The Kummer map of the elliptic curve `W` over the perfect field `K` for `m ≠ 0`, from the
points of `W` over `K` to the underlying `ℤ`-module of
`continuousCohomology 1 (W.galoisTorsion m)`, the first continuous cohomology of
`Field.absoluteGaloisGroup K` with coefficients in the `m`-torsion points over
`AlgebraicClosure K`. A point `P` goes to the image, under the connecting map
`ContinuousCohomology.δ (W.kummer_contShortExact hm) 0 1 rfl` of the Kummer sequence, of the
inverse of `ContinuousCohomology.zeroIso` applied to the invariant point
`Point.baseChange K (AlgebraicClosure K) P`.
