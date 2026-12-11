# Outputs of Algorithm 1

`IsAlgorithmOneOutput M td p Ô` (only the tree of `M` is
used): there are matrices `Uᵛ` of top `m` left singular vectors of `P^{v,v}_{1,2}` under the
weight `p` such that, for every node `u` with root-to-`u` path `H`, some whitening `W` of the
symmetrized second moment `M₂ᵘ` (projections `Uᵘ` and `⊗_{v ∈ H} Uᵛ`) gives
`Ôᵘ = Uᵘ Θ̂ᵘ`, where `Θ̂ᵘ` is the recovery step of Algorithm 3 with routine `td` applied to the
symmetrized third moment `M₃ᵘ`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1, Algorithm 1, and Appendix E.4, Algorithm 3.
