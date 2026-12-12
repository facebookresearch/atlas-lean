# Path marginal of the first three observations

For test functions `α`, `β`, `γ` of
the observations on the root-to-`u` path `H` at times `1`, `2`, `3`,
`E[α(x¹|_H) β(x²|_H) γ(x³|_H)] = ∑ₕ ρ(h) (O^Hᵀ α)(h) (T^H (O^Hᵀ β ⊙ T^H (O^Hᵀ γ)))(h)`, where
`ρ`, `T^H`, `O^H` are the initial law, transition matrix and emission matrix of the tree HMM
restricted to `H`: the nodes off the path are summed out.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1, Lemma 1 and Corollary 1.
