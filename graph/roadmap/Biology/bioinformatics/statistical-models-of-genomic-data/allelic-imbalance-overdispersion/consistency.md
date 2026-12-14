# Consistency of product-projection spectral learning for tree HMMs

Let `M` be a tree
HMM with node set `V`, `m` hidden states and `n` observations per node, such that every
emission matrix `Oᵘ` and every node co-occurrence matrix `P^{u,u}_{2,1}` has rank `m`
(Assumption 1) and, for every node `u` with root-to-`u` path `H_u`, the path co-occurrence
matrix `P^{H_u,H_u}_{1,2}` has rank `m^{|H_u|}` (Assumption 2). Let `td` be a tensor routine
with recovery constants `c₀ > 0` and `C₀`. Let `X 0, X 1, …` be independent measurable random
observation triples on a probability space, each with law `M.obsLaw`. Then there is
`ε(N) → 0` such that, as `N → ∞`, the probability of the following event tends to `1`: for
every output `Ô` of Algorithm 1 on the empirical law of `X 0, …, X (N - 1)` there are
permutations `σ u` of the hidden states with `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ ε(N)` in operator norm for
every node `u`, where `Ôᵘ Π^{σ u}` has `i`-th column the `σ u i`-th column of `Ôᵘ`.

## Sources

- C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.3, Assumptions 1–2 and Theorem 1; A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky, *Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014), Theorem 5.1.
