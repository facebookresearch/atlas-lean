# Class probabilities of the next generation

For class frequencies `x`,
`θ_j = ∑_{i = 0}^{k} w_i x_i · childClassProb i j`: a parent of class `i` is chosen with
probability `w_i x_i` and its child lands in class `j` with probability `childClassProb i j`.

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (display for `θ_j`).
