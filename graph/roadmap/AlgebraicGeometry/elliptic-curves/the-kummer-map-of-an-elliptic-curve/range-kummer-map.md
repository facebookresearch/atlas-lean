# Range kummer Map

Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the range of the Kummer map `W.kummerMap hm` is the kernel of the map
`H¹(G_K, W[m]) ⟶ H¹(G_K, W(AlgebraicClosure K))`, on the underlying `ℤ`-modules of continuous
cohomology of `G_K = Field.absoluteGaloisGroup K`, induced by the inclusion
`W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of the `m`-torsion points.
