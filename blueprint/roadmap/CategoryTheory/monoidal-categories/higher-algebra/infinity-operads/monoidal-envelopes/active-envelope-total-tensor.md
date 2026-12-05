# Total tensor is left adjoint to the singleton inclusion

For a symmetric monoidal infinity-category $C$, the functor $L:\operatorname{Env}(C^\otimes)\to C$, $(X_i)_{i\in I}\mapsto\bigotimes_{i\in I}X_i$, is a symmetric monoidal left adjoint to the lax symmetric monoidal singleton inclusion $C\hookrightarrow \operatorname{Env}(C^\otimes)$. Its value on the empty tuple is the unit of $C$.

## Proof sketch

A map from a tuple to a singleton lies over the unique active fold $I_+\to\langle1\rangle$. A coCartesian lift of this fold gives its tensor and the initial map to a singleton. These reflections assemble to the left adjoint. Disjoint union of tuples becomes tensor of their total tensors, supplying its symmetric monoidal structure.

## Depends on

- [The symmetric monoidal envelope of an infinity-operad](active-monoidal-envelope.md)
- [Adjunction of infinity-categories](../../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Symmetric monoidal infinity-category](../../derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), RemarkIII.3.4, pp298–299, complete coCartesian-fold reflection proof.
