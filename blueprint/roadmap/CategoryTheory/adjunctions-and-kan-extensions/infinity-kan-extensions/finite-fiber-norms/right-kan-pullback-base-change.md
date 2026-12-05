# Right Kan extension base change on a homotopy fiber square

Let $f:X\to Y$ be a map of Kan complexes, $P=X\times_YX$, and $p_0,p_1:P\to X$ its projections. Suppose the stated right Kan extensions exist. Then there is a natural equivalence

$$f^*f_*\simeq(p_0)_*(p_1)^*$$

of functors $\operatorname{Fun}(X,C)\to\operatorname{Fun}(X,C)$, with the homotopy-fiber transport retained.

## Proof sketch

At $x\in X$, both values are the limit of the same diagram over points $x'$ equipped with a path $f(x)\simeq f(x')$. The pointwise right Kan formula identifies these homotopy-fiber index categories naturally, including their transport in $x$.

## Depends on

- [Pointwise right Kan extension](../pointwise-right-kan-extension.md)
- [Adjunction of infinity-categories](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), ConstructionI.1.7, p216, base-change square and equivalence; direct pointwise proof of the same formula.
