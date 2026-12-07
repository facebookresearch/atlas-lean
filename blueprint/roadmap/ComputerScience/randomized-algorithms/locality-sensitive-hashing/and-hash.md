# AND-construction

From a family `h : Ω → X → Y` of hashes indexed by seeds, the hash
with seed `ω : Fin r → Ω` maps `x` to the tuple of the `r` hashes `h (ω j) x`. It collides on a
pair exactly when all `r` component hashes do.
