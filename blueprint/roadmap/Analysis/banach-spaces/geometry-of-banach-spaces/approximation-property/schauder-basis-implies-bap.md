# A Schauder basis gives BAP

A Banach space with a continuous-coordinate Schauder basis has BAP, with a bound given by its finite basis constant.

## Proof sketch

The partial projections are finite rank and converge pointwise. Their uniform bound and the compact-uniform convergence lemma give lambda-BAP after enlarging the bound to at least1.

## Depends on

- [The continuous-coordinate Schauder model](../schauder-bases/schauder-coordinate-model.md)
- [The bounded approximation property](bounded-approximation-property.md)

## Proof depends on

- [The Schauder basis constant](../schauder-bases/schauder-basis-constant.md)
- [Bounded pointwise convergence is uniform on compact sets](bounded-pointwise-compact-uniform-convergence.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction, printed p81, basis⇒BAP.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), partial projections and exists_norm_proj_le.
