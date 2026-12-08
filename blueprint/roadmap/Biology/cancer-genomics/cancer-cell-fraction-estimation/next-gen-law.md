# Law of the next generation

From a generation with class counts `m` and `∑_i m_i ≠ 0`,
the next generation of `M` cells is `Multinomial(M; θ_0, …, θ_k)` with `θ_j = classProb x j`
at the frequencies `x_j = m_j / ∑_i m_i`, as a `PMF` on count vectors. By convention the empty
generation (`∑_i m_i = 0`) is followed by the empty generation.

## Sources

- N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245 (multinomial update).
