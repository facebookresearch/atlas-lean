# Class of a child of a class-`i` parent

The probability that a child of a parent in
class `i` lies in class `j`: for `j < k` it is `C(d - i, j - i) u^(j - i) (1 - u)^(d - j)` if
`i ≤ j` and `0` if `i > j`; for `j = k` it is `reachTopProb i`.

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (summand of `θ_j`).
