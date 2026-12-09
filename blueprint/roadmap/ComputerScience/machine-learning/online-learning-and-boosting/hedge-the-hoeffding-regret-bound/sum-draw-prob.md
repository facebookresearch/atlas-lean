# Draw probabilities form a probability distribution

For a fixed list of `T` loss vectors
and positive initial weights on `n > 0` experts, the probabilities of the `n ^ T` draw sequences of
length `T` (written as `List.ofFn d` for `d : Fin T → Fin n`) add up to `1`.
