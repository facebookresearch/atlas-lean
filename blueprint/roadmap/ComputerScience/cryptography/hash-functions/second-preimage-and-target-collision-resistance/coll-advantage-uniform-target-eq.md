# Uniform-target collision advantage

A collision finder that independently samples an
`n`-bit target and a `k`-bit tape, then returns the target and its answer `A`, has advantage
against the unit-key hash `H` equal to the probability of a distinct answer with the same digest
(Boneh and Shoup, Definition 8.6 and (8.17)).
