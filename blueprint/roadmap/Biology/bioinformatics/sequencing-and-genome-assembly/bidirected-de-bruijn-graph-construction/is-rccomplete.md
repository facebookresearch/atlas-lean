# Reverse-complement-complete sequence

For a letter map `c : α → α` and natural numbers
`k` and `t`, the sequence with `t` windows of length `k` read off `u : ℕ → α` is
reverse-complement complete of order `k` when for every word `x : Fin k → α` some window
`factor u k i` with `i < t` equals `x` or `rc c x`.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse complement, palindrome, RC complete sequence).
