# Pick Index

Scanning a list of weights `w_0, w_1, …` in order, the first index `j` with
`y < w_0 + ⋯ + w_j`, and the length of the list if there is none: `pickIndex (a :: l) y` is `0`
when `y < a` and `pickIndex l (y - a) + 1` otherwise.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12).
