# Structures on the domain `ℕ`

A structure assigns to each relation name `r : ℕ` a
possibly infinite set of `ℕ`-tuples: `Structure = ℕ → Set (List ℕ)`. Every constant `c` is
the domain element `c`, since `Term.eval` is the identity on constants.
