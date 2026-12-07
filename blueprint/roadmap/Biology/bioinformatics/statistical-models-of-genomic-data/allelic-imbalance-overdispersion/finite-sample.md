# Finite-sample accuracy of product-projection spectral learning for tree HMMs

For
recovery constants `c₀ > 0` and `C₀` there is `C > 0` with the following property. Let `M`
be a tree HMM with `D = card V` nodes, `m` hidden states and `n` observations per node, and
`td` a tensor routine with recovery constants `c₀`, `C₀`. Let `σ₁, σ₂, σ₃, π_min > 0` be lower
bounds: `σ₁` on the `m`-th singular value of every `Oᵘ`, `σ₂` on the `m`-th singular value of
every `P^{u,u}_{1,2}`, `σ₃` on the `m^{|H_u|}`-th singular value of every `P^{H_u,H_u}_{1,3}`,
and `π_min` on every probability `πᵘᵢ` of state `i` at node `u` at time `2`. Let
`0 < δ ≤ 1/2`, `ε > 0`, and let `X 0, X 1, …` be independent measurable random observation
triples on a probability space, each with law `M.obsLaw`. If `N` is at least `C` times the
maximum of `D² / (σ₂² σ₃²)`, `m / (σ₁² σ₂²)`, `m² / (σ₁⁶ σ₃⁶ π_min³)`,
`m / (σ₂² σ₁⁸ ε²)` and `m² / (σ₃⁶ σ₁¹⁴ π_min⁴ ε²)`, each times `log (D / δ)`, then with
probability at least `1 - δ` every output `Ô` of Algorithm 1 on the empirical law of
`X 0, …, X (N - 1)` admits permutations `σ u` of the hidden states such that, for every node
`u` and with each estimate computed by Algorithm 2 from `Ô` and the same empirical law:

* `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ ε` in operator norm;
* if `u` is the root, the initial-law estimate, read through `σ u`, is within `ε` of the law of
  `z¹ᵤ`, and the pair estimate, read through `σ u` in both indices, is within `ε` in operator
  norm of the joint law of `(z²ᵤ, z¹ᵤ)`;
* if `u` has parent `w`, the initial pair estimate, read through `(σ u, σ w)`, is within `ε` in
  operator norm of the joint law of `(z¹ᵤ, z¹_w)`, and the transition estimate, read through
  `(σ u, σ w, σ u)`, is within `ε` in tensor operator norm of the joint law of
  `(z²ᵤ, z²_w, z¹ᵤ)`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2, with Algorithm 2 of Appendix A; A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014), Theorem 5.1.
