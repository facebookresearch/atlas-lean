# Strong symmetric monoidal functors of complete Segal models

Fix two special covariant finite-pointed-set diagrams $B,C$ of complete $n$-fold Segal spaces at the same finite height $n$. Write $B_m,C_m$ for their values at $\langle m\rangle=\{0,\ldots,m\}$ pointed at zero. A strong symmetric monoidal functor from $B$ to $C$ is a point of the derived mapping space $\operatorname{Map}^h_\otimes(B,C)$ in the localized diagram model. This is a morphism in the full $(\infty,1)$-subcategory of special diagrams, not just a map between $B_1$ and $C_1$.

Use the product of the Γ presentation and the complete $n$-fold presentation. Its localizing maps impose specialness in the first variable and the complete Segal and essential-constancy conditions in the others. Equivalently, use the iterated projective localization. Between fibrant local diagrams the weak equivalences are levelwise weak equivalences. For a projectively cofibrant resolution $q:QB\to B$ and an injectively fibrant resolution $i:C\to RC$ in the underlying diagram models, both levelwise weak equivalences, the comparison is

$$
\operatorname{Map}(QB,C)\xrightarrow{i_*}\operatorname{Map}(QB,RC)
\xleftarrow{q^*}\operatorname{Map}(B,RC).
$$

Both arrows are weak equivalences; the simplicial sets on this line consist of maps of the **whole diagrams** and their simplicial families. The identity from the projective to the injective localization is a left Quillen equivalence.

## Strict representatives and operations

A strict natural transformation $F:B\to C$ represents the point given by $F\circ q$ or $i\circ F$. With $s_m^B,s_m^C$ the single-label comparisons, its compatibility with the operation spans is expressed by

$$
F_r\circ B(u)=C(u)\circ F_m,\qquad
s_m^C\circ F_m=(F_1)^m\circ s_m^B
$$

for every pointed $u:\langle m\rangle\to\langle r\rangle$, at every categorical multi-index. Each $F_m$ commutes with faces and degeneracies. These are the comparison squares for permutations and substitution as well as folds. For the empty and binary folds they compare the unit and tensor of the two diagrams, using the Segal equivalences in the localization, not chosen strict inverses. The word *strong* concerns the functors; lax or oplax naturality of a transformation between them is a separate choice.

## Adjunctions in the hom layers

For a cell of height $1\le d<n$, take $d-1$ successive hom objects at its parallel boundaries and at their images under the functor. At each step the hom object is the homotopy fibre of the source and target map at the two specified endpoints. In comparing adjunctions, keep the chosen homotopy bicategories of these layers and the pseudofunctor $P$ interpreting the map between them, including its identity and composition isomorphisms. The transported witness for $f\dashv g$ is the [image adjunction](pseudofunctor-adjunctions.md) with those isomorphisms, the images of the specified unit and counit, and both triangle equations. This uses the presentation comparisons, not a strict identification of the diagram's cells with those of a replacement. Duality of objects instead uses the monoidal homotopy category. Lurie's Claim 2.3.19 concerns factorization of symmetric monoidal functors whose source has duals through the fully dualizable part of the target, not a choice of representatives for the triangle equations.

## Depends on

- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Enriched monoidal functors and Day convolution](../../../enriched-categories/development-route/enriched-day-monoidal.md)
- [The hom object as an endpoint fibre](hom-objects-and-parallel-cells/endpoint-hom-fibre.md)
- [Parallel cells with a fixed boundary](hom-objects-and-parallel-cells/parallel-cell-boundaries.md)
- [Functorial bicategory extraction and replacement invariance](functorial-bicategories.md)
- [The image of an adjunction under a pseudofunctor](pseudofunctor-adjunctions.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655, Definitions 3.3 and 3.6 (pp. 567–568).
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/abs/1502.06526v3), *Advances in Mathematics* 307 (2017), 147–223. Author manuscript, Definition 2.9, Lemma 2.10 and Definition 2.11 (pp. 11–12), Definition 6.3 and the discussion following Remark 6.4 (pp. 31–32), Definitions 6.10–6.11 (p. 33), Lemmas A.6 and A.8, Remark A.7, Proposition A.9 and Examples A.10–A.11 (pp. 54–56).
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, 129–280, Definitions 2.3.6, 2.3.13 and 2.3.16 (pp. 182–185) for adjunctions and object duality; Claim 2.3.19 (pp. 185–186) for the separate factorization.
