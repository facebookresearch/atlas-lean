# Extension by zero is ambidextrous on empty or contractible fibers

Let $f:X\to Y$ be a $(-1)$-truncated map of Kan complexes and let $C$ be a pointed infinity-category. Its pointwise left and right Kan extensions exist, and the canonical comparison $f_!\to f_*$ is an equivalence. An empty fiber contributes the zero object; a contractible fiber contributes its single transported value.

## Proof sketch

Pointwise Kan extensions are computed over the homotopy fibers. Limits and colimits of a contractible diagram identify with its transported value; an empty diagram gives the initial or terminal zero object. The comparisons agree through transport over $Y$, so assemble to an equivalence of functors.

## Depends on

- [Pointwise left Kan extension](../pointwise-left-kan-extension.md)
- [Pointwise right Kan extension](../pointwise-right-kan-extension.md)
- [Is Zero Object](../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/is-zero-object.md)

## Expansion

- Construct the comparison from the native arrow-core zero-object predicate to the generic pointed infinity-category zero-object data, preserving its semantic mapping-space condition. The native predicate alone supplies no such comparison.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), LemmaI.1.8 and its pointwise construction, p216.
