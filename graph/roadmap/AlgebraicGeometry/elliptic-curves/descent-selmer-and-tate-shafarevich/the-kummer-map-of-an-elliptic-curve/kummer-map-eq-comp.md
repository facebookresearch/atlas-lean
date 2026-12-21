# Kummer Map eq comp

Let `W` be an elliptic curve over a perfect field `K` and let `m ≠ 0` be a natural number.
Then the Kummer map `W.kummerMap hm` is the generic Kummer map `TopRep.kummerMap` of the discrete
divisible representation `W.galoisPoints`, after the identification `W.pointsAddEquivInvariants`
of the points over `K` with the invariant points and followed by the map on `H¹` induced by the
isomorphism `W.galoisPointsTorsionByIso m` of the generic `m`-torsion with the `m`-torsion
points.
