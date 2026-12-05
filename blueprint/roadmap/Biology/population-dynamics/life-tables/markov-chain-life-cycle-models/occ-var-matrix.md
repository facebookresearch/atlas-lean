# Occupancy variance matrix

**Occupancy variance matrix** `V = (2 N_dg - I) N - N ⊙ N` (Jenouvrier et al. 2018,
Eqs. (4)-(7)): `N_dg` is the diagonal matrix with the diagonal of the fundamental matrix
`N`, and `⊙` (`Matrix.hadamard`) is the elementwise product. Its entries are the variances
of the occupancy times.
