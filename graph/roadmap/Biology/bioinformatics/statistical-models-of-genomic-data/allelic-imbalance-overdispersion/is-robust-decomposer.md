# Recovery guarantee of a tensor power routine

`IsRobustDecomposer td c₀ C₀`: for every
`V` with `Vᵀ V = 1`, weights `λᵢ > 0`, and tensor `G` within operator norm `E` of
`∑ᵢ λᵢ Vᵢ ⊗ Vᵢ ⊗ Vᵢ` with `E ≤ c₀ λᵢ / card μ` for every `i`, there is a permutation `σ` with
`‖td G (σ i) - Vᵢ‖ ≤ C₀ E / λᵢ` for every `i`.

## Sources

- A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014), Theorem 5.1, as used in C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, proof of Lemma 11, step 4.
