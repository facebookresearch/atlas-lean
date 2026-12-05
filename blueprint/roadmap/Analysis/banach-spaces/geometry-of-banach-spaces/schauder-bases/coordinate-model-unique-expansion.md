# Continuous coordinates give unique expansions

The continuous-coordinate Schauder model gives a unique convergent expansion for every x. Over R this agrees with the unique scalar prefix-expansion definition.

## Proof sketch

Apply each continuous f_k to a proposed convergent series. After the k-th term the scalar partial sums equal its k-th coefficient by biorthogonality, so that coefficient must be $f_k(x)$. Conversely, for a real Banach space with unique convergent scalar prefix expansions, the coordinate-continuity theorem supplies the bounded coordinate maps and hence the same continuous-coordinate data.

## Depends on

- [The continuous-coordinate Schauder model](schauder-coordinate-model.md)
- [Schauder basis](is-schauder-basis.md)

## Proof depends on

- [Schauder coordinates are continuous](schauder-coordinate-continuity.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), GeneralSchauderBasis.ortho and expansion.
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Basis definition, printed p81.
