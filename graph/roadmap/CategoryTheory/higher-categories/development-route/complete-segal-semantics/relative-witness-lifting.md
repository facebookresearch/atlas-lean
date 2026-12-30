# Relative lifting of full-dualizability witnesses

First prove proposition-level reflection: a symmetric monoidal equivalence of the specified higher targets reflects full dualizability of the image of a fixed object x. This follows from an inverse symmetric monoidal equivalence and object-equivalence invariance; it does not specify literal lifts of a chosen witness record.

For the stronger relative construction, fix a simplicial model category M of the chosen Γ diagrams, an actual trivial fibration q:X→Y in M, and witness-shape inclusions iᵣ:Wᵣ→Wᵣ₊₁ that are actual cofibrations in M. Give compatible maps Wᵣ→X and Wᵣ₊₁→Y with a commuting square. Assume the shape interpretation identifies restriction along iᵣ with restriction of the stated witness records, including x and all previously fixed cells, endpoints, paths, units, counits and triangles. The model lifting axiom then gives Wᵣ₊₁→X whose restriction is literally the previous map. Iterate these relative lifts through the required heights.

Establish the witness-shape presentations, their cofibrations and this record interpretation before applying the conditional construction. In particular, a homotopy-bicategory adjunction does not automatically give a compatible coherent target extension retaining all chosen representatives for both triangles. Riehl–Verity's Remark 4.3.12 makes this limitation explicit in the quasi-categorical case. An objectwise trivial-fibration assertion for underlying values is not by itself a substitute for a trivial fibration in the chosen Γ model, nor does it establish cofibrancy of the shape inclusions.

## Depends on

- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Recursive full dualizability on actual cells](recursive-full-dualizability.md)
- [Weak preservation, replacement choices and accessibility](../../../../Topology/homotopical-algebra/model-category-development/functorial-replacements.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)

## Proof depends on

- [Cofibrations lift against trivial fibrations](../../../../Topology/homotopical-algebra/model-category-development/model-category-structures/cofibration-trivial-fibration-lifting.md), for the lifting axiom in item 4.

## Expansion

1. The published proposition-level reflection theorem at fixed ambient height and fixed x.
2. Duality/adjunction witness shapes, boundary inclusions and their actual projective or other chosen model cofibrations.
3. The commuting-square interpretation of a fixed lower witness record and a compatible target extension.
4. Model trivial-fibration lifting and compatible extensions preserving every earlier record literally.
5. A two-height example containing both triangles and the first recursive adjunction.
6. Comparison of the interpreted tower with the proposition-level statement; reflection through other weak equivalences remains a separate comparison.

## References

- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), Current Developments in Mathematics 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Claim 2.3.19 and Definition 2.3.21, pp. 185–186, for preservation and equivalence-invariant full dualizability.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), Algebraic & Geometric Topology 19 (2019), 533–655, [DOI:10.2140/agt.2019.19.533](https://doi.org/10.2140/agt.2019.19.533). §2.3.1 and Remark 2.13, pp. 556–557, for the complete n-fold model-equivalence comparison.
- Emily Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definitions 11.2.1 and 11.3.1, pp. 137–138. The weak factorization system (cofibrations, trivial fibrations) gives the conditional relative lift.
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526), Advances in Mathematics 307 (2017), 147–223, [DOI:10.1016/j.aim.2016.11.014](https://doi.org/10.1016/j.aim.2016.11.014). The link is the author manuscript of the published paper. Definitions A.1–A.5, Lemma A.6 and Example A.11 for the specified simplicial Γ-model presentation. Lemma 7.9 supplies a higher adjunctibility reflection argument but does not itself preserve a previously fixed lower witness record literally.
- Emily Riehl and Dominic Verity, [*Homotopy coherent adjunctions and the formal theory of monads*](https://emilyriehl.github.io/files/adjunctions.pdf), Advances in Mathematics 286 (2016), 802–888, [DOI:10.1016/j.aim.2015.09.011](https://doi.org/10.1016/j.aim.2015.09.011), Theorem 4.3.11 and Remark 4.3.12, pp. 846–847. One specified triangle representative can be retained; retaining both is not guaranteed. This is a boundary on claims of literal coherent extension, not a substitute for an all-height model lifting theorem.
