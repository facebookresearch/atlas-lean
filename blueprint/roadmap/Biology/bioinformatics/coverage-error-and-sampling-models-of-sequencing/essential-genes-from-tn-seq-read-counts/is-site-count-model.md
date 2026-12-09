# The FiTnEss hierarchical model of a gene

On a measure space `(Ω, μ)`, an inverse fitness
`X : Ω → ℝ` and site counts `Y : Fin N → Ω → ℕ` follow the model with mixing law `ν` when they are
measurable and, for every measurable `A ⊆ ℝ` and every `d : Fin N → ℕ`,
`μ {ω | X ω ∈ A ∧ ∀ i, Y i ω = d i}` equals the `ENNReal.ofReal` of
`∫ x in A, ∏ i, (1 - siteSuccessProb x) ^ d i * siteSuccessProb x ∂ν`: the source's Eqs. (1)–(2)
with the mixing law `ν` in place of the lognormal law and the capped success probability.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, Eqs. (1)–(2).
