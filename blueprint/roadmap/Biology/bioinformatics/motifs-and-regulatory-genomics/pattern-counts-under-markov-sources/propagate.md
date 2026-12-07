# Propagation algorithm for the pattern count in a set of sequences

For a natural number
`n`, a finite index type `ι` and a list of sequences, each given by a real row vector `m` indexed
by `ι` and the list of the pairs `(P_k, Q_k)` of real matrices of its positions, the algorithm
starts from the polynomial `U = 1` and, for each sequence in turn, sets the polynomial state
vector `E ← U m`, then for each position `E ← T_{n+1}(E (P_k + y Q_k))`, computed as
`E(q) ← T_{n+1}(∑_p (P_k(p, q) E(p) + Q_k(p, q) y E(p)))` with `T_{n+1}` the truncation
`truncate n`, and finally `U ← ∑_q E(q)`. It returns the last `U`. All its products are products
of a polynomial with a real number or with `y`.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Algorithms, Algorithm 1.
