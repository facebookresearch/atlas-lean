# Law of the sequence of generations

For population sizes `N : ℕ → ℕ` and a
generation-`0` state `m₀`, the measure on sequences `ω : ℕ → Fin (k + 1) → ℕ` of generations
given by Mathlib's Ionescu-Tulcea trajectory measure `Kernel.traj` of the kernels
`driverKernel N`, started at time `0` from `m₀`. The size `N 0` is not used, since generation `0`
is the given state `m₀`.

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245.
