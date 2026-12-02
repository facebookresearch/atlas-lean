# The centred weights depend on the cutoff

**The centred weights depend on the cutoff** (Ramos-Onsins et al. 2023, Section 2.2.2): for
`n = 4` and `c ≠ c'`, the centred weights of `2 (1 - f) - c / f` and of `2 (1 - f) - c' / f`
are related by no factor (by `centredWeights_tajima_watterson_four`, the second entries give
`c = a c'` for a factor `a`, and then the first entries give `a = 1`), in particular by no
positive factor, which would leave the test unchanged (`linearNeutralityTest_const_mul`). So
two different cutoffs `N` in `c = 1 / log N` give centred weights that are not positive
multiples of each other, whereas the normalized weights of `2 (1 - f)` and `c / f` do not
depend on `c ≠ 0` (`normalizedWeights_const_mul`): of the two forms, only the normalized one
avoids the dependence on the cutoff.
