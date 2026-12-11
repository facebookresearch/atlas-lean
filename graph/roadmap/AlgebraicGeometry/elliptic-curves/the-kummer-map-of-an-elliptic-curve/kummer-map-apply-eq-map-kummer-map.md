# Kummer Map apply eq map kummer Map

Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the Kummer map `W.kummerMap hm` sends a point `P` of `W` over `K` to the image, under the map
on `H¹` induced by the isomorphism `W.galoisPointsTorsionByIso m`, of the value of the generic
Kummer map `TopRep.kummerMap` of `W.galoisPoints` at the invariant point
`Point.baseChange K (AlgebraicClosure K) P`.
