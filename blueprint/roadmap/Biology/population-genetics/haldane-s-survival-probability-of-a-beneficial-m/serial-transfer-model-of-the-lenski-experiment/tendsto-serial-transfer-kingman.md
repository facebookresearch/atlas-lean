# Kingman limit of the neutral serial-transfer Cannings model

**Kingman limit of the neutral serial-transfer Cannings model** (González Casanova, Kurt,
Wakolbinger and Yuan 2016, Theorem 2.5). Fix `r > 0` and `γ > 1`. Each day starts with `N`
founders whose Yule(`r`) families are stopped at the deterministic time `σ = log γ / r`, and the
next day's `N` founders are a uniform sample of the end-of-day population; the daily
offspring-count vectors are i.i.d. and exchangeable with sum `N`, so days form the Cannings
model `W N`. The mechanism hypothesis states its one-day law: family sizes are i.i.d. with the
Yule mass at `σ` (Lemma A.3; geometric with mean `γ`), and conditional on the sizes the
offspring counts are multivariate hypergeometric (uniform sampling). Then for every sample size
`n` and every `T > 0`, the rescaled ancestral partition process
`t ↦ B^{(N,n)}_{⌊N t / (2(1-1/γ))⌋}` on `[0, T]` converges weakly in the Skorokhod J1 topology
to Kingman's `n`-coalescent started from singletons: convergence in distribution of the
`SkorokhodPartitionSpace`-valued variables `rescaledAncestralPath` to `kingmanPath`, for the
i.i.d. parent-map laws and the CTMC input law. The finite-dimensional distributions converge
to `kingmanFDD` (stated as a consequence). Moreover, the pair-coalescence probability per
day satisfies `N * c_{γ,N} → 2 * (1 - 1 / γ)`, and the coalescent effective size satisfies
`N_e * 2 * (1 - 1 / γ) / N → 1`, i.e. `N_e ~ N / (2 * (1 - 1 / γ))` days. The source samples
`n ≤ N` individuals; for fixed `n` this holds eventually, and the ancestral chain uses identity
steps where `n > N`. The càdlàg fallbacks in the path definitions are used only on a null set
of inputs (not proved here).

## Sources

- A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, "An individual-based model for the Lenski experiment, and the deceleration of the relative fitness", Stochastic Process. Appl. 126 (2016), 2211–2252, https://doi.org/10.1016/j.spa.2016.01.009. Numbering of the preprint arXiv:1505.01751: neutral model Definition 2.1, sampling rule Definition 2.3, ancestral process Definition 2.4, Theorem 2.5, proof in Appendix A.
