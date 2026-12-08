# Trivial cyclotomic spectra are left adjoint to TC

For spectra A and cyclotomic spectra X there is a natural equivalence Map_CycSp(A^triv,X)≃Map_Sp(A,TC(X)). Here TC(X)=MapSpec_CycSp(S^triv,X).

## Proof sketch

By the universal property of spectra, the colimit-preserving symmetric monoidal functor of Definition 2.9 tensors the cyclotomic unit $\mathbb 1=S^{\mathrm{triv}}$ by the input spectrum $A$. The right adjoint to tensoring the unit by spectra is the mapping spectrum $\operatorname{MapSpec}_{\mathrm{CycSp}}(\mathbb 1,-)$. This is integral $\mathrm{TC}$, yielding the stated mapping-space adjunction on all cyclotomic spectra.

## Depends on

- [The trivial cyclotomic spectrum functor](trivial-cyclotomic-spectrum-functor.md)
- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)

## Proof depends on

- [lax equalizer mapping space](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/lax-equalizers/lax-equalizer-mapping-space.md)
- [integral tc fiber formula](../../cyclotomic-spectra-and-tc-maps/integral-tc-fiber-formula.md)

## Expansion

Construct the mapping-spectrum adjunction in the presentably monoidal stable categories and identify its unit and counit on the trivial cyclotomic objects.

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Definition 2.9, p. 419, and §2.1 for the description of integral TC by maps from the cyclotomic sphere.
