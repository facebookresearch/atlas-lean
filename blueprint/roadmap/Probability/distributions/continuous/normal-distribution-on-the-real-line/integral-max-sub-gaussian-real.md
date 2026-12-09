# Expected positive part of a shifted Gaussian variable

Let `μ` and `m` be real numbers
and `v ≠ 0` a variance. For `X ~ N(μ, v)`,
`E[max (X - m) 0] = √(v / (2π)) e^{-(μ - m)² / (2v)} + (μ - m) (1 + erf ((μ - m) / √(2v))) / 2`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3 (the integral representation of `P(S)` and its evaluation by the change of variables of the proof of Theorem 1).
