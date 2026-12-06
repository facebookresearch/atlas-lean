# A semiadditive infinity-category

Let $C$ be an infinity-category with a zero object, finite products and finite
coproducts. It is semiadditive if, for every $X,Y$, the canonical map
$X\amalg Y\to X\times Y$, with identity diagonal entries and zero off-diagonal
entries, is an equivalence. Write $X\oplus Y$ for this biproduct.

Zero maps factor through a zero object. For $f,g:X\to Y$, the sum on
$\pi_0\operatorname{Map}_C(X,Y)$ is represented by
$X\xrightarrow{\Delta}X\oplus X\xrightarrow{f\oplus g}Y\oplus Y
\xrightarrow{\nabla}Y$.

## Depends on

- [Limit in an infinity-category](../infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Colimit in an infinity-category](../infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Is Zero Object](../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/is-zero-object.md)
- [Mapping Space](../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [checked edition](https://arxiv.org/pdf/1707.01799v2), Definition I.1.1(i–iii), pp10–11; the source uses preadditive for semiadditive.

## Expansion

1. Build the identity/zero comparison map from the chosen finite product and coproduct universal diagrams.
2. Build the diagonal/codiagonal addition on mapping components and its monoid laws; references to limits alone do not infer that this operation is represented as a native object.
