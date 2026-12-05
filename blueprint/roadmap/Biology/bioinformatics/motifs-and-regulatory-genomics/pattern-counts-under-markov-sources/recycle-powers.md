# Recycling algorithm for the pattern count in a set of sequences

For a natural number
`n`, real matrices `P` and `Q` indexed by a finite type `ι`, a natural number `d` and a list of
sequences, each given by a real row vector `m` indexed by `ι` and a length `ℓ`, the algorithm
starts from the polynomial `U = 1`, the polynomial column vector `E = 1ᵀ` of ones and the length
`ℓ' = d`, and, for each sequence `(m, ℓ)` in turn, applies `ℓ - ℓ'` times (no time when
`ℓ ≤ ℓ'`) the step `E ← T_{n+1}((P + y Q) E)`, computed as
`E(p) ← T_{n+1}(∑_q (P(p, q) E(q) + Q(p, q) y E(q)))` with `T_{n+1}` the truncation
`truncate n`, then sets `U ← T_{n+1}(U ∑_p m(p) E(p))` and `ℓ' ← ℓ`. It returns the last `U`.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Algorithms, Algorithm 2.
