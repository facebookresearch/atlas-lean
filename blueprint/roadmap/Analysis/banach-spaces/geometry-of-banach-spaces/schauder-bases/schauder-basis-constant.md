# The Schauder basis constant

For a continuous-coordinate basis b in a nonzero Banach space, its basis constant is sup_N ||P_N|| in[1,infinity]. It is finite. Equivalently it is the least bound for $||sum_{n<N} a_n e_n||≤C||sum_{n<M}a_n e_n||$ when N≤M.

## Construction

Banach–Steinhaus bounds the partial projections because they converge on every vector. A prefix fixing a nonzero basis vector has norm at least $1$. Finite combinations give the coordinate inequality; density and continuity give the converse.

## Depends on

- [Schauder partial-sum projections](schauder-partial-sum-projections.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction, printed p81, bc(x_n).
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), SchauderBasis.exists_norm_proj_le and enormProjBound.
