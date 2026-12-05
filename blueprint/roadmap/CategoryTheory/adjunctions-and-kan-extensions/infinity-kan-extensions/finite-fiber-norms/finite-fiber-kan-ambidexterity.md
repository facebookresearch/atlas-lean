# Finite fibers have the canonical sum-to-product norm

Let $f:X\to Y$ be a $0$-truncated map of Kan complexes with finite homotopy fibers, and let $C$ be semiadditive. Pointwise left and right Kan extensions exist. The canonical norm $\mathrm{Nm}_f:f_!\to f_*$ is an equivalence, whose value is the finite coproduct-to-product matrix with identity on matching fibers and zero elsewhere.

## Proof sketch

For a finite discrete fiber, the Kan extensions are its finite coproduct and product. Semiadditivity identifies them by the displayed matrix. Applying the diagonal construction starts from the $(-1)$-truncated diagonal and gives that matrix; its universal definition transports coherently over the base, independently of an enumeration.

## Depends on

- [Pointwise left Kan extension](../pointwise-left-kan-extension.md)
- [Pointwise right Kan extension](../pointwise-right-kan-extension.md)
- [A semiadditive infinity-category](../../../higher-categories/semiadditivity/semiadditive-infinity-category.md)

## Proof depends on

- [Extension by zero is ambidextrous on empty or contractible fibers](minus-one-truncated-kan-ambidexterity.md)
- [The norm constructed from invertible diagonal ambidexterity](diagonal-kan-norm-construction.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), LemmaI.1.9, p216; norm matrix from ConstructionI.1.7.
