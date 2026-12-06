# Forward three-view matrix of a path

`A = O^H diag(ρ) T^H` on the root-to-`u` path
`H`, with `ρ = pathInit H` and `T^H = pathTrans H`: entry `(a, h)` is
`∑ h₁, O^H(a, h₁) ρ(h₁) T^H(h₁, h)`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of Lemma 2.
