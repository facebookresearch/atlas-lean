# Coverage rate

For `N` processed inserts,
`coverRate N G m μ s z = max (N · coverProb G m μ s z) 0`, as a nonnegative real
(`Real.toNNReal`).

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 3, Eq. (6), and Methods, Proof of Theorem 3 (`μ = N · P(S)`).
