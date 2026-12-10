# Probability that a child reaches the top class

For a parent with `i` mutated drivers,
`Pr[Bin(d - i, u) ≥ k - i]` for the binomial number of new mutations among its `d - i` unmutated
drivers, as the binomial upper tail
`binomTail (d - i) (k - i) u = ∑_{r = k - i}^{d - i} C(d - i, r) u^r (1 - u)^(d - i - r)`
(natural subtraction).

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Results, p. 2240 (cancer once any `k` of the `d` genes are mutated), and Methods, “Wright-Fisher process”, p. 2244 (per-gene mutation probability `u`, no back mutation).
