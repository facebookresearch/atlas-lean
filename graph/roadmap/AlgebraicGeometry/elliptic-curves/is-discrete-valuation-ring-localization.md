# The local rings of an elliptic curve at its affine points are discrete valuation rings

Let `W` be an elliptic curve over an algebraically closed field `F`. For every nonzero prime ideal
`P` of `W.CoordinateRing`, the localization at `P` is a discrete valuation ring.

The analogue at the point at infinity is the instance
`IsDiscreteValuationRing W.LocalRingAtInfinity` in
`MathlibExt.AlgebraicGeometry.EllipticCurve.LocalRingAtInfinity`, by the same criterion.

## Sources

- William Fulton, *Algebraic Curves*, 3rd ed., 2008, §3.2, Theorem 1 and its proof, pp. 34–35.
