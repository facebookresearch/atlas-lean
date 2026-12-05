# Stability and presentability of spectral local systems

Fix universes U contained in V. Let S be a U-small Kan complex and let Sp_U denote the source's stable presentable infinity-category of U-small spectra, viewed in V. Then C_S=Fun(S,Sp_U) is stable and presentable relative to U-small colimits; limits and colimits are computed at each s in S. No finiteness or nonemptiness assumption on S is required.

## Proof sketch

HTT Proposition 5.5.3.6 applies to the U-small index and the presentable target: accessibility follows from HTT 5.4.4.3 and pointwise colimits from 5.1.2.2. Fibers and cofibers are pointwise, so the stable-category criterion gives stability, exactly HA Proposition 1.1.3.1.

## Depends on

- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Stable Infinity Category](../../../../../not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Presentable infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [The category of spectra](../../../spectra.md)

## Expansion

1. Derive presentability of the chosen spectrum localization with the
   prescribed universe, and identify its finite exact squares.
2. Construct the coherent functor category on a small space and show
   that its evaluation functors jointly detect equivalences and compute
   limits and colimits pointwise.
3. Bound its accessibility rank and prove that its zero object and
   bicartesian-square criterion are inherited pointwise.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i), proof opening, author p. 28.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.3.6 and proof, p. 463; Proposition 5.4.4.3 and Proposition 5.1.2.2 as cited there.
- Jacob Lurie, Higher Algebra, 18 September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Proposition 1.1.3.1 and proof, p. 30.
