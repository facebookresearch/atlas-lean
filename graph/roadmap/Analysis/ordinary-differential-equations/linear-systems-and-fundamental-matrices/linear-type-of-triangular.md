# Planar linearization: type of a triangular matrix

For a real `2 × 2` matrix `M` with
`M 0 1 = 0` or `M 1 0 = 0`, `linearType (tr M) (det M)` is `stableNode` if `M 0 0 < 0` and
`M 1 1 < 0`, `unstableNode` if `M 0 0 > 0` and `M 1 1 > 0`, `saddle` if `M 0 0 * M 1 1 < 0`, and
`degenerate` if `M 0 0 * M 1 1 = 0`.

## Sources

- derived here.
