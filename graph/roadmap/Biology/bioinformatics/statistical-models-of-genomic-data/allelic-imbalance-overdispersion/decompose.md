# Recovery step of Algorithm 3

For a tensor routine `td` and the whitened tensor
`G = M₃(W, W, W)` with vectors `v̂ᵢ = td G i`, column `i` is `G(v̂ᵢ, v̂ᵢ, v̂ᵢ) (Wᵀ)⁻¹ v̂ᵢ`;
Mathlib's inverse of a singular matrix is `0`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, Algorithm 3, lines 4–7.
