# Γ-convergence of ensemble costs

**Γ-convergence of ensemble costs** (Scagliotti et al., Theorem 2.2, second part). Let `Θ`
be a compact metrizable space with its Borel σ-algebra, and let `P : Θ → Params n` be a
continuous family (`IsContinuousFamily`) of parameter vectors that are admissible
(`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`,
`T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let probability measures `μₖ` converge
weakly-∗ to `μ` (convergence in `ProbabilityMeasure Θ`), and let each `D⋆ₖ` be an admissible dose
(`admissibleDoses`) that minimises the cost `𝒥ₖ` for `μₖ` (`ensembleCost`) over the admissible
doses. Then `𝒥ₖ(D⋆ₖ)` converges to the infimum of the cost `𝒥` for `μ` over the admissible doses,
and every weak `L²(0, T)` limit `D` of a subsequence of `(D⋆ₖ)` (`WeakL2Tendsto`) is an
admissible dose that minimises `𝒥`.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2.
