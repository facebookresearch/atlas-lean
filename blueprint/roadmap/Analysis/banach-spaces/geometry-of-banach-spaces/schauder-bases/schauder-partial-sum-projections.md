# Schauder partial-sum projections

Let $b=(e_n)$ be a Schauder basis of a normed space over a nontrivially normed field, with coordinates $f_n$. The $N$th partial-sum projection is the continuous linear map $P_Nx=\sum_{n<N} f_n(x)e_n$. The projections satisfy $P_NP_M=P_{\min(N,M)}$ and $P_Nx\to x$. Their ranges are the spans of the first $N$ basis vectors and have dimension $N$.

## Sources

- The mathlib Community, [Bases.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean#L287-L328), `SchauderBasis.proj`, `range_proj_eq_span`, `finrank_range_proj`, `tendsto_proj` and `proj_comp`.
