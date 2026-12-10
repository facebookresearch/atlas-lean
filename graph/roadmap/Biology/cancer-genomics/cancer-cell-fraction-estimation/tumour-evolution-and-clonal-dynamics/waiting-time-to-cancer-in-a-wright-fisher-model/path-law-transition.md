# Transition of the driver-accumulation Wright–Fisher path law at every generation

For
population sizes `N`, an initial state `m₀`, a generation `t`, a set `A` of histories of the
generations `0, …, t` and a state `b`, the probability under `pathLaw P N m₀` that the history
lies in `A` and generation `t + 1` equals `b` is the integral over the event that the history
lies in `A` of `nextGenLaw P (N (t + 1)) (ω t) b`, the probability that the next generation of
`N (t + 1)` cells is `b` given generation `t`.

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process", https://doi.org/10.1371/journal.pcbi.0030225.
