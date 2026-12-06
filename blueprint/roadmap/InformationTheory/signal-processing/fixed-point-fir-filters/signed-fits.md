# Signed Fits

The integer `z` is representable as a signed `w`-bit code:
`signedMinCode w ≤ z ≤ signedMaxCode w`, that is `-2 ^ (w - 1) ≤ z ≤ 2 ^ (w - 1) - 1` for
`1 ≤ w`. At `w = 0` the range is `{-1, 0}` by the same formula.
