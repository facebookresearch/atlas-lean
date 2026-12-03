# Schauder partial-sum projections

For the continuous-coordinate basis b, put $P_N x=sum_{n<N} f_n(x)e_n$. P_N is continuous and finite rank, P_NP_M=P_min(N,M), and P_Nx→x. Its range is $span(e_0,…,e_{N−1})$.

## Construction

Finite sums of rank-one continuous operators give P_N; biorthogonality gives the projection identities and the range. Expansion is the defining convergence.

## Depends on

- [The continuous-coordinate Schauder model](schauder-coordinate-model.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), SchauderBasis.proj, range_proj_eq_span, tendsto_proj.
