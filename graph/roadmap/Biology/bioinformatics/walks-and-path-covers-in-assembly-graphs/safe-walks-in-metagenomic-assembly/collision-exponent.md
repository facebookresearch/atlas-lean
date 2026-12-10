# Cross collision exponent of two letter laws

For laws `p q` on a finite alphabet `A`,
$F(p, q) = -\log \sum_{a \in A} p(a) q(a)$, with the probabilities read in `ℝ`. When the supports
of `p` and `q` are disjoint the sum is `0`, and Lean's convention `Real.log 0 = 0` gives the value
`0`.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 2.3 (the cross-entropy $F(p, p')$).
