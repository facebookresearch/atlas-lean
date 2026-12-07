# Decomposable lookup tables

For fixed `c > 0` and `k`, a family of tables
`T m` of size `N = 2^(c*m)` is `c`-decomposable with `k` subtables when each `T m`
can be reconstructed from `k` tables of size `2^m = N^(1/c)` by a multilinear
polynomial in `k` variables of total degree at most `k`, using fixed chunk
assignments for that size, and each subtable's multilinear extension can be
evaluated in `O(log N)` scalar operations.

Indices are `c` chunks of `m` bits. The runtime clause is interpreted for a
size family: constants `C` and `D` may depend on the field, `c`, `k` and the family,
but are independent of `m`, the subtable and the evaluation point. Circuit size
counts additions, subtractions and multiplications; constants and input access
are free, and circuit construction and bit operations are outside this model.
Circuits may depend on the size and subtable, but not on the evaluation point.
The additive constant includes `m = 0` (`N = 1`); `c = 0` is excluded.
The wanted data is a predicate together with its complete defining equivalence.

## Sources

- S. Setty, J. Thaler and R. Wahby, "Unlocking the Lookup Singularity with Lasso", EUROCRYPT (2024), IACR ePrint 2023/1216; A. Arun, S. Setty and J. Thaler, "Jolt: SNARKs for Virtual Machines via Lookups", EUROCRYPT (2024), IACR ePrint 2023/1217.
