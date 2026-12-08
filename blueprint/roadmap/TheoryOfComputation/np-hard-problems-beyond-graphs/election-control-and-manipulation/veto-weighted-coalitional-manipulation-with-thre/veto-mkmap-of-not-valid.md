# The map on every other bit string, exactly

For every bit string `x` that does not decode
to a well-formed instance (it fails to decode, or decodes to a tuple with a vote whose ranking
is not a permutation of `[0, 1, 2]`, or with `p ≥ 3`), `vetoMKMap x` is exactly the canonical
bytes `bitEncode ([], [], 1)`: no items, no knapsacks and target `1`.
