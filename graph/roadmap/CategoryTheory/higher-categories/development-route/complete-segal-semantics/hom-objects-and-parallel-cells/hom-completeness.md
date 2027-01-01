# Completeness of lower-height hom objects

Let $n\ge 0$ and let $C$ be a fibrant complete $(n+1)$-fold Segal space. For every pair of vertices $x,y$ of $C_{0,\ldots,0}$, the endpoint homotopy fibre $H_C(x,y)$ is a complete $n$-fold Segal space. At height zero this means a space, represented by a Kan complex.

Explicitly, for $n>0$ each remaining direction satisfies the Segal and completeness conditions with the other indices fixed. Globularity is retained as well: writing $H=H_C(x,y)$, the degeneracy map

$$
H_{a_1,\ldots,a_{i-1},0,0,\ldots,0}
\longrightarrow H_{a_1,\ldots,a_{i-1},0,b_{i+1},\ldots,b_n}
$$

is a weak equivalence for every $1\le i < n$ and all nonnegative indices shown. A diagram-fibrant representative of $H$ is fibrant in the localized model. No extra completion step is part of taking the hom.

## Depends on

- [The hom object as an endpoint fibre](endpoint-hom-fibre.md)
- [Complete multi-fold Segal model structures](../../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)

## Proof depends on

- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](../../../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md)

## References

- Rune Haugseng, [*Iterated spans and classical topological field theories*](https://arxiv.org/pdf/1409.0837v5#page=36), *Mathematische Zeitschrift* 289 (2018), arXiv:1409.0837v5, Definition 4.10 (p. 19) for closure under the endpoint pullback, Theorem 7.18 (i) ⇒ (ii) and its proof (pp. 36, 38–39) for completeness, and Remark 7.23 (p. 37) for the completeness tests.
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3#page=11), *Advances in Mathematics* 307 (2017), arXiv:1502.06526v3, Definitions 2.6–2.7 and Lemma 2.8 (pp. 11–14) for the coordinate conditions, Lemma A.6, Remark A.7 and Example A.10 (pp. 54–56) for localized fibrancy.
