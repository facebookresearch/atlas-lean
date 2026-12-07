# Null CDF

For a probability measure `ν` on `ℝ` and natural numbers `N` and `n`, the lower
tail `lowerTail (nullLaw ν N) n` equals
`∫ x, ∑ k ∈ range (n + 1), negBinomialPMF N (siteSuccessProb x) k ∂ν`, the negative binomial CDF
at `n` averaged over `ν`.

## Sources

- B. E. Poulsen, R. Yang, A. E. Clatworthy et al., *Defining the core essential genome of Pseudomonas aeruginosa*, Proc. Natl. Acad. Sci. USA 116 (2019), 10072–10080, SI Appendix, Eq. (4).
