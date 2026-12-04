# The finite-group Tate functor is exact

For a finite normal kernel $G\subset H$, the relative Tate functor

$$(-)^{tG}:\operatorname{Fun}(BH,\mathrm{Sp})\longrightarrow\operatorname{Fun}(B(H/G),\mathrm{Sp})$$

is exact, retaining its coherent quotient action. The ordinary finite-group Tate functor is the case $H=G$.

## Proof sketch

Homotopy orbits are a pointed left adjoint, so preserve finite colimits; homotopy fixed points preserve finite limits. Between stable categories both are exact. The pointwise cofiber of their natural norm is therefore exact. The relative case uses the same argument over the quotient classifying space and its pointwise finite diagrams.

## Depends on

- [The Tate spectrum of a finite group action](../../../stable-structure/stable-limits-and-exactness/tate-spectrum.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), DefinitionI.1.13 p218 and exactness used in PropositionIII.1.1 pp285–286.
