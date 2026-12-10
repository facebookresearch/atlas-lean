# The sequences that attain the bound are the covering pairs of paths

Let `α` be a finite
alphabet, `c : α → α` an involution, `k` and `t` natural numbers and `u : ℕ → α` such that the
sequence with `t` windows of length `k` read off `u` is reverse-complement complete. Then
`2 * t = |α| ^ k` exactly when the windows of the sequence and the windows of its reverse
complement, two paths in the de Bruijn graph of order `k - 1`, form together a list without
repetition that contains every word of length `k`.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.2, Theorem 1.
