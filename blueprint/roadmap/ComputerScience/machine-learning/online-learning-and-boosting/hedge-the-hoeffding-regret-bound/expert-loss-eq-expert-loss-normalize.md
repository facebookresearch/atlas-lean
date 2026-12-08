# Rescaling identity for an expert

For `a < b`, every expert `i` and every list of `T`
cost vectors, expert `i`'s total cost equals `T a + (b - a) L_i`, where
`L_i = ∑_t (c_t(i) - a) / (b - a)` is its total normalized loss.
