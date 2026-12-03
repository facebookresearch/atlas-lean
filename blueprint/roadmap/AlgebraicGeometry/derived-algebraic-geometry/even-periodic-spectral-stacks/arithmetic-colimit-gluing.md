# Finite arithmetic localization tests detect colimit preservation

If an exact functor of stable cocomplete categories preserves colimits after every
p-local scalar localization and after inverting some integer N, then it preserves all
colimits.

## Proof sketch

The scalars for which colimit preservation holds form a stable retract-closed tensor
ideal of spectra. An arithmetic square combines S[1/N] with the finitely many p-local
tests for p dividing N to put the sphere in that ideal.

## Depends on

- [Stable Infinity Category](../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Exact Functor](../../../Topology/not-yet-classified/stable-infinity-category-models/exact-functor.md)
- [The category of spectra](../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Sources

- A. Mathew and L. Meier, Affineness and chromatic homotopy theory, Journal of Topology 8 (2015), 476–528 — [checked edition](https://arxiv.org/abs/1311.0514), Lemma 4.16 and its arithmetic-square proof, pp29–30.

## Expansion

- Construct the target scalar-localization functors for the stated stable cocomplete categories and the finite arithmetic sphere pullback used by the tensor-ideal argument. Specify the localized comparison maps; exactness alone must not be used to assume that F commutes with arbitrary spectrum tensoring before colimit preservation is proved.
