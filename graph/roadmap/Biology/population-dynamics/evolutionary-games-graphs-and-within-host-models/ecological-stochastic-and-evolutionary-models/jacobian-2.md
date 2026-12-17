# Allelopathic phytoplankton model with fear: Jacobian matrix

For all real `a`, `b`, `c`,
`k`, `m`, `x`, `y`, `jacobian a b c k m x y` is the matrix with rows
`(b (1 - 2 x - c y), -b c x)` and
`(-y (k / (1 + k x)² + a + m y), 1 / (1 + k x) - 2 y - a x - 2 m x y)`, with quotients by `0`
read as `0`.

The source's matrix (12) is written for its system (6), whose parameters are positive.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1, (12).
