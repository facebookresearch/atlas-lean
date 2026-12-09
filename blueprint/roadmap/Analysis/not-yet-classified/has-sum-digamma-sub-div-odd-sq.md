# Digamma Series Closed Forms

For every natural shift `n`, the series
`∑_{k ≥ 1} (ψ((2k + 2n + 5)/4) − ψ((2k + 2n + 3)/4))/(2k + 1)²`
has the following real value, viewed in `ℂ`, where `G` is Catalan's constant, `H_m` is the
`m`-th harmonic number, and all sums below run over the stated inclusive ranges. For `n = 0`:
`−4 + (1 − G)π + (π²/4) log 2 + (7/4) Re ζ(3)`. For `n = 1`:
`5/3 − (1 − G)π + (1 − log 2) π²/4 − (7/4) Re ζ(3)`. For `n = 2`:
`−14/5 + (1 − G)π + (log 2 − 1/2) π²/4 + (7/4) Re ζ(3)`. For odd `n ≥ 3`:
`3 − (1/8) ∑_{j=1}^{(n−1)/2} (4j+1)(H_{2j−1} − 2H_{4j−1}) / (j²(2j+1)²)
− ∑_{j=1}^{(n−1)/2} 1 / ((2j+1)²(4j+1)) + 4 ∑_{j=1}^{n} (−1)^j / (2j+1) − (1 − G)π
+ (1 − log 2 − (1/2) ∑_{j=1}^{(n−1)/2} 1 / (j(2j+1))) π²/4 − (7/4) Re ζ(3)`.
For even `n ≥ 4`:
`−10/3 − (1/8) ∑_{j=1}^{(n−2)/2} (3+4j)(H_{2j−1} − 2H_{4j−1}) / ((j+1)²(2j+1)²)
− ∑_{j=1}^{(n−2)/2} (4j³+j²−4j−2) / ((j+1)²(2j+1)²(4j+3)(4j+1))
− 4 ∑_{j=1}^{n} (−1)^j / (2j+1) + (1 − G)π
+ (log 2 − 1/2 − (1/2) ∑_{j=1}^{(n−2)/2} 1 / ((j+1)(2j+1))) π²/4 + (7/4) Re ζ(3)`.
The Lean summation index starts at zero, so its first term corresponds to `k = 1` in the formula
above. This is Theorem 1 of Abdulsalam's paper.
