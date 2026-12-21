# Fixation probability in the weak-mutation regime

For a population size `N : ℕ`, a
selection strength `β : ℝ` and a fitness difference `Δ : ℝ`,
$\mathrm{pFix}\,N\,\beta\,\Delta = \mathrm{kimuraFixation}(N\beta\Delta, 1/N)$: this is
$(1 - e^{-2\beta\Delta})/(1 - e^{-2N\beta\Delta})$ when $N\beta\Delta \ne 0$, and $1/N$ when
$N\beta\Delta = 0$, with $1/0$ read as $0$.

## Sources

- introduced here, for the probability of fixation $p_{\mathrm{fix}}(\Delta f)$ of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Methods, "Transition probabilities", Eq. (1)), which is stated there as $(1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$, Kimura's probability of fixation.
