# Weight Matrix

The weight matrix `W` of a ranked genealogy (Kim, Rosenberg and Palacios 2020): for `j ≤ i`,
entry `(i, j)` is the length of the time span from the bottom of the interval `i` to the top of
the interval `j` (intervals counted from the root, from `0`); entries above the diagonal are
zero. In the source's notation, indexed from `1` with change-point times `u_1 > ⋯ > u_{n+m-1}`,
this entry is `W_{i+1,j+1} = u_{j+1} - u_{i+2}`.
