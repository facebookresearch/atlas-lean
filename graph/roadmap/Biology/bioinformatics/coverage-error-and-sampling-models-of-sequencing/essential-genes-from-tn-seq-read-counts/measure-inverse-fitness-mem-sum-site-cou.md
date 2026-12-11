# Given the inverse fitness, the gene total is negative binomial

Let `μ` be a measure on
`Ω`, `ν` a finite measure on `ℝ`, and `X : Ω → ℝ`, `Y : Fin N → Ω → ℕ` follow
`IsSiteCountModel μ ν X Y`. Then for every measurable `A ⊆ ℝ` and every `n : ℕ`,
`μ {ω | X ω ∈ A ∧ ∑ i, Y i ω = n}` equals the `ENNReal.ofReal` of
`∫ x in A, negBinomialPMF N (siteSuccessProb x) n ∂ν`.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, Eq. (3).
