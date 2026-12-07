# All-arity symmetric monoidal higher functor semantics

Let A:Fin_*→CSSₙ be the specified special covariant Γ object. For every finite arity m and every categorical multi-index, retain the Segal comparison A(m)→A(1)ᵐ and the finite-pointed-set maps for folds, permutations and substitution. These encode the unbiased symmetric monoidal (∞,n)-structure, including the nullary unit. Interpret operations through these derived equivalences and their coherent comparison maps.

Construct strong symmetric monoidal higher functors and their strong, lax or oplax higher transformation objects using the published complete n-fold constructions, keeping these variants distinct. Functoriality in finite pointed sets and the higher mapping constructions retain unit, permutation, substitution, associativity and interchange coherence at every height. Weak Segal equivalences supply derived operation correspondences; they do not provide unspecified strict pointwise inverses.

## Depends on

- [Functorial bicategory extraction and replacement invariance](functorial-bicategories.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Enriched monoidal functors and Day convolution](../../../enriched-categories/development-route/enriched-day-monoidal.md)

## Expansion

1. All arities and categorical multi-indices, including the nullary operation and zero labels.
2. Finite-pointed-set maps and coherent permutation, unit, substitution and associativity comparisons.
3. Strong symmetric monoidal functors, the distinct higher transformation variants and their maximal groupoidal cores.
4. Completion and established presentation comparisons preserving the structures in the derived sense.
5. The actual parameter and boundary data; any chosen strict inverse requires its own justification.

## Strict Γ maps and recursive semantic comparisons

A strict natural map of the specified Γ diagrams gives commuting squares for every Segal and finite-pointed-set operation map at every multi-index. After the stated semantic comparisons, it determines the structured higher functor and the induced unit/tensor comparisons. On recursive hom layers, use the chosen homotopy-bicategory interpretations and their coherent compositor/unitor comparisons to transport the actual adjunction units, counits and both triangles.

The structured-map statement uses this explicit diagram and semantic comparison data. It does not require assuming an internal monoidal functor object, or asserting a raw Cartesian model law beyond the presentation's established hypotheses.

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526), Advances in Mathematics 307 (2017), 147–223, [DOI:10.1016/j.aim.2016.11.014](https://doi.org/10.1016/j.aim.2016.11.014). The link is the author manuscript of the published paper. Definitions 6.1 and 6.3 and Remarks 6.2–6.4 for variance and special Γ objects at every categorical multi-index; Proposition 6.5 and Remark 6.6 for the lax/oplax and strong constructions; Definitions 6.7–6.8 and Corollary 6.9 for higher symmetric monoidal transformations; Definition 6.10 for the nullary unit; Definition 6.11 for the recursive Hom object. Appendix A, Lemma A.6 and Examples A.10–A.11 give the specified model presentations.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), Algebraic & Geometric Topology 19 (2019), 533–655, [DOI:10.2140/agt.2019.19.533](https://doi.org/10.2140/agt.2019.19.533). Definitions 3.3 and 3.6, Lemma 3.7 and Example 3.9, pp. 566–569, for symmetric monoidal complete n-fold objects, functors, completion and presentation compatibility. Example 3.8 is the homotopy-category interpretation, not the sole all-height source.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), Current Developments in Mathematics 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Definitions 2.3.6, 2.3.13 and 2.3.16 and Claim 2.3.19 for the adjunction/duality convention and structured preservation.
