# Recycling algorithm with binary powers for the pattern count in a set of sequences

For a
natural number `n`, real matrices `P` and `Q` indexed by a finite type `ι`, a natural number `d` and
a list of sequences, each given by a real row vector `m` indexed by `ι` and a length `ℓ`, the
algorithm starts from the polynomial `U = 1`, the polynomial column vector `E = 1ᵀ` of ones and the
length `ℓ' = d`, and, for each sequence `(m, ℓ)` in turn, computes the power `B` of `P + y Q` with
exponent `ℓ - ℓ'` by binary exponentiation, applying `T_{n+1}` after each product of two matrices,
with `ℓ - ℓ'` read as `0` when `ℓ ≤ ℓ'`, then sets `E ← T_{n+1}(B E)`,
`U ← T_{n+1}(U ∑_p m(p) E(p))` and `ℓ' ← ℓ`, with `T_{n+1}` the truncation `truncate n` applied
entrywise. It returns the last `U`. It is a `TimeM` computation that charges one unit for each
product of two matrices (in the binary exponentiation), one for each product `B E` of a matrix and a
vector, and one for each product of the polynomial `U` with `∑_p m(p) E(p)`; additions, truncations
and products with real numbers are free.

## Sources

- G. Nuel, L. Regad, J. Martin and A.-C. Camproux, Algorithms for Molecular Biology 5 (2010), 15, Algorithms, Algorithm 3, of which this is a variant: there the powers `(P + y Q)^(2^k)` are computed once, in a shared table, and each power `(P + y Q)^(ℓ - ℓ')` is assembled from them; here each power is computed by its own binary exponentiation.
