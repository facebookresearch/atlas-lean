# Metrizable locally convex spaces are bornological

Every metrizable real or complex locally convex space is bornological; completeness is not required.

## Proof sketch

Use the first-countable continuity argument for a bounded-preserving linear map. Its proof takes a shrinking balanced basis, chooses points witnessing noncontinuity, and rescales them to a convergent, hence bounded, sequence whose image violates boundedness.

## Depends on

- [Locally convex spaces over the real or complex field](../foundations/locally-convex-space.md)
- [Bornological locally convex spaces](bornological-space.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/ContinuousOfBounded.lean), LinearMap.continuous_of_locally_bounded, lines80–128.
- Jean Dieudonné and Laurent Schwartz, La dualité dans les espaces (F) et (LF), Annales de l’Institut Fourier 1 (1949), 61–101 — [source edition](https://www.numdam.org/item/AIF_1949__1__61_0.pdf), Proposition6, pp.71–72.
