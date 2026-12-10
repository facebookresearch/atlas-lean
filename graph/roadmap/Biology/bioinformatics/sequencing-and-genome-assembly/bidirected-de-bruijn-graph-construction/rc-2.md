# Reverse complement of a word

Given a letter map `c : α → α` and a word
`x = x₀ x₁ ⋯ x_{k-1}`, written as `x : Fin k → α`, its reverse complement is the word
`c(x_{k-1}) ⋯ c(x₁) c(x₀)`, that is, `j ↦ c (x (k - 1 - j))`.

## Sources

- Orenstein and Shamir (2013), doi:10.1093/bioinformatics/btt230, Section 2 (reverse complement, palindrome, RC complete sequence).
