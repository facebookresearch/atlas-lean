# The class of an étale torsor pulled back along an isomorphism: `α^*(P) = (P ×_X Y)`

**The class of an étale torsor pulled back along an isomorphism: `α^*[P] = [P ×_X Y]`.** For
an isomorphism of schemes `α : Y ≅ X` and an `M`-torsor `P` on the small étale site of `X`, the
class in étale `H¹` of the pulled-back torsor `P ×_X Y` (`torsorPullback`) is the pullback along
`α` (`cohomologyPullback`) of the class of `P`, through the identification of the inverse image of
`M` with `(pushforward α.inv).obj M` (`pullbackIsoPushforwardInv`).
