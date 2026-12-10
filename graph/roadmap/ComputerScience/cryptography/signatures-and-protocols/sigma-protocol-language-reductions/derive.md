# Deriving a Sigma protocol from statement and witness maps

The new protocol has relation
`R`, uses the original coin, commitment, challenge and response types, runs the prover of `P` on
`(g x, f x w)` and runs its verifier on `g x`. The maps need not satisfy either condition of a
language reduction (Boneh and Shoup, §20.2, p. 829) to define this protocol.
