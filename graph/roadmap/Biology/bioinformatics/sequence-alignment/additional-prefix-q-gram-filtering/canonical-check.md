# Canonicity check of a match

Let `w : Fin b → ℕ` be block widths, block `i` starting at
position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`), let `d ∈ ℕ` and
`h = ⌊d / 2⌋`, and let `s`, `t` be lists over a type with a Boolean equality test,
`y : Fin k → Fin b` block indices and `p : Fin k → ℤ` offsets. The check runs in the cost monad
`TimeM`. It scans the blocks `z = 0, 1, …, b - 1` in increasing order with a pointer `m` into `y`,
starting at `m = 0`, and charges one operation for each block it scans. At block `z` it stops if
`m = k`. Otherwise it tries block `z` at each offset `-h ≤ r ≤ h` in increasing order, charging
one operation per offset. The pair `(z, r)` is a candidate when `z ≠ y m`, or when `z = y m` and
`r < p m`. For each candidate it charges `w z` more operations, one per position of block `z`,
and compares the entries of `s` at the positions `q z, …, q z + w z - 1` that exist with those of
`t` at the positions `n, …, n + w z - 1` that exist, where `n = q z + r`; the comparison succeeds
when `n ≥ 0` and the test reports the two lists equal, entry by entry. Then it moves the pointer
to `m + 1` if `z = y m`, and goes on to the next block. It charges nothing else, and returns
`true` exactly when no comparison succeeds.

## Sources

- K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*, Bioinformatics 27(4) (2011), 464–470, Section 2.2 and Eq. (2), which gives the test for the blocks skipped below a block of the match.
