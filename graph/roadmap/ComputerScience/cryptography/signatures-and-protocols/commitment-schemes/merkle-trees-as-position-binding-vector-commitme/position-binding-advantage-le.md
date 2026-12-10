# Position binding of Merkle trees from collision resistance

**Position binding of Merkle trees from collision resistance** (the concrete analogue of
Boneh and Shoup, Theorem 8.8): for every keyed node hash family `F` (an arbitrary key distribution
`F.gen`) and
every position-binding adversary `A` (with arbitrary coins), the success probability in the
position-binding experiment for the Merkle vector commitments `scheme (F.hash s) n` under a key
`s ← F.gen` is at most the collision-finding advantage of `reduction F n A` against `F`.
