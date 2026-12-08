# The penalized log-likelihood is monotone along the EM iterates

Under the hypotheses of
`emStep_iterate_isDist` (probability vectors `π`, `θ` with positive entries, a positive mapping
quality for every fragment, `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`), the
sequence `n ↦ D.penalizedLogLik (D.emStep^[n] (π, θ)).1 (D.emStep^[n] (π, θ)).2` is monotone.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", the EM iteration of the E-step and M-step displays.
