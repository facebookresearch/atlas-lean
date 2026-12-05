# Orthogonal projections are contractions

For a complete linear subspace M of a real or complex inner product space H, its orthogonal projection P_M:H→M has operator norm at most1 and ||P_M x||≤||x||. H itself need not be complete; $M=\{0\}$ is included.

## Proof sketch

The orthogonal decomposition and Pythagoras give ||P_M x||²≤||x||². The operator norm bound follows by the norm estimate.

## Depends on

- [A complete subspace has an orthogonal projection](../of-complete-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean), Submodule.orthogonalProjectionOnto_norm_le and norm_orthogonalProjectionOnto_apply_le, lines385–410.
