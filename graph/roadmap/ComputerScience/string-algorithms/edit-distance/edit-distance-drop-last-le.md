# Deleting the last elements does not increase the edit distance

For lists `x` and `y`
over a type whose Boolean equality test agrees with equality, the distance from `x.dropLast` to
`y.dropLast` is at most the distance from `x` to `y`.

## Sources

- S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads", arXiv:1601.07086 (2016), Section 4.3, inequality (3).
