# Lower bound on the length of an RC complete sequence

Let `α` be a finite alphabet with
decidable equality, `c : α → α` an involution, `k` and `t` natural numbers and `u : ℕ → α`. If
the sequence with `t` windows of length `k` read off `u` is reverse-complement complete, then
`|α| ^ k + P ≤ 2 * t`, where `P` is the number of palindromes of length `k`: every palindrome is
a window, and of every other word at least one of it and its reverse complement is a window.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 3.1, Proposition 1, Eq. (1).
