# p-completion commutes with homotopy fixed points

For a prime $p$, a Kan complex $S$, and $X\in\mathrm{Fun}(S,\mathrm{Sp})$, the canonical map $(\lim_S X)^\wedge_p\to\lim_S(X^\wedge_p)$ is an equivalence. In particular, p-completion commutes with homotopy fixed points of a group action.

## Proof sketch

Apply the limit over $S$ to the pointwise completion units. Reducing this map modulo $p$ identifies it with the limit of the pointwise mod-$p$ equivalences by limit commutation for the Moore spectrum. Its target is p-complete because local objects are closed under limits: mapping from every mod-p-acyclic spectrum into that limit is the limit of contractible spaces. Apply the reflector's universal property.

## Depends on

- [p-complete objects in a stable category](../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)
- [Homotopy fixed points of a spectrum with group action](../../../stable-structure/homotopy-groups-and-t-structures/homotopy-fixed-points-of-spectrum.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Proof depends on

- [Mod-p quotients commute with spectral limits](mod-p-quotient-commutes-with-spectral-limits.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), discussion after diagram (1), p. 266.
- Jacob Lurie, *Higher Algebra*, September 2017 — [text](https://www.math.ias.edu/~lurie/papers/HA.pdf), Propositions 1.1.3.1 and 1.1.4.1.
- Piotr Pstrągowski, *Synthetic spectra and the cellular motivic category*, Invent. Math. 232 (2023), 553–681 — [published article](https://doi.org/10.1007/s00222-022-01173-2), §7.4 ($p$-complete objects).
