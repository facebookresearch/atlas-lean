# Closed quotients of Fréchet spaces are Fréchet

For a closed linear subspace N of a real or complex Fréchet E, E/N with its quotient locally convex topology is Fréchet.

## Proof sketch

Choose the compatible complete translation-invariant metric given by the countable seminorm family. The infimum distance over N gives a Hausdorff quotient metric whose balls are the quotient images of source balls. From a quotient Cauchy sequence choose a subsequence with summable successive distances, lift its increments with source distances $below2^{-k}$, and sum them in complete E. Its quotient converges, hence so does the original Cauchy sequence. This gives full metric completeness without first assuming a quotient map is onto a Fréchet target.

## Depends on

- [Fréchet spaces](../foundations/frechet-space.md)
- [Quotient module](../../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Metrizable locally convex spaces have countable seminorm descriptions](../foundations/metrizable-countable-seminorm-characterization.md)
- [Open mapping theorem for Fréchet spaces](../../../f-spaces/open-mapping-frechet.md)

## Sources

- Jean Dieudonné and Laurent Schwartz, La dualité dans les espaces (F) et (LF), Annales de l’Institut Fourier1 (1949),61–101 — [source edition](https://www.numdam.org/item/AIF_1949__1__61_0.pdf), §3,p.65,closed subspaces and closed quotients of spaces(F).
