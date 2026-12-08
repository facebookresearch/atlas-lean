# Rescaling identity for the algorithm

Let `n > 0`, `a < b`, `η` any real, and `w` positive
initial weights on the `n` experts. For every list of `T` cost vectors, the cost paid by Hedge run
on the normalized losses (`algCost`) equals `T a + (b - a) L`, where `L` is the Hedge loss on the
normalized losses `(c - a) / (b - a)`. (With `n = 0` the left side is `0`, so the identity can
fail when `T a ≠ 0`.)
