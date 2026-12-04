# The norm constructed from invertible diagonal ambidexterity

Let $f:X\to Y$ be a map of Kan complexes and $\delta:X\to P=X\times_YX$ its diagonal. Assume the required Kan adjoints exist and an equivalence $\mathrm{Nm}_\delta:\delta_!\simeq\delta_*$ is given. The unit, its inverse, and the counit give

$$(p_0)^*\longrightarrow\delta_*\delta^*(p_0)^*\simeq\delta_*\xrightarrow{\mathrm{Nm}_\delta^{-1}}\delta_!\simeq\delta_!\delta^*(p_1)^*\longrightarrow(p_1)^*.$$

Adjunction gives $\mathrm{id}\to(p_0)_*(p_1)^*\simeq f^*f_*$. Its mate under $f_!\dashv f^*$ is the norm $\mathrm{Nm}_f:f_!\to f_*$. This construction retains the base parameter rather than merely producing a pointwise nonequivariant map.

## Construction

The two diagonal restrictions are identity because $p_i\delta=\mathrm{id}_X$. Apply the adjunction unit/counit, the specified inverse diagonal norm, and right Kan base change in the displayed order. Taking the mate assembles a natural transformation over $Y$.

## Depends on

- [Pointwise left Kan extension](../pointwise-left-kan-extension.md)
- [Pointwise right Kan extension](../pointwise-right-kan-extension.md)
- [Adjunction of infinity-categories](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Proof depends on

- [Right Kan extension base change on a homotopy fiber square](right-kan-pullback-base-change.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), ConstructionI.1.7, p216, exact sequence of units, inverse diagonal norm, base change and adjunction.
