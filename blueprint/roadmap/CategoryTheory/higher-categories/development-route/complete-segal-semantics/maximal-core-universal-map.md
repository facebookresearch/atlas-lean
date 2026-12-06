# Maximal cores and their derived universal mapping property

Let Mₙ be the specified simplicial model presentation of complete n-fold Segal spaces, with n fixed. Construct the simplicially enriched constant-extension/zero-evaluation adjunction cₙ ⊣ eₙ and its Quillen compatibility. For Kan K and fibrant C, prove that the comparison

RMap₍Mₙ₎(cₙK, C) → RMap₍SSet₎(K, Core(C))

is a weak equivalence, natural in both variables. Retain the adjunction's projection, unit/counit and the chosen replacement maps. In the complete presentation, Core(C) is ordered evaluation at zero in every categorical direction. For a noncomplete presentation, complete before using zero evaluation to identify the maximal groupoidal core.

The comparison concerns the entire derived mapping space, equivalently the groupoidal core of the higher functor object. It does not identify the uncored higher functor category with a groupoid. In the projective diagram model, constant extension is the free diagram at the all-zero object; in other presentations retain the actual Quillen comparison and replacements. A constant Kan diagram need not be Reedy fibrant.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [The maximal core of a quasi-category is Kan](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/quasi-category-core-is-kan.md)
- [The maximal core is right adjoint to groupoid inclusion](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/core-right-adjoint.md)
- [Categorical equivalences preserve maximal Kan cores](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/categorical-equivalence-core-invariance.md)
- [Weak preservation, replacement choices and accessibility](../../../../Topology/homotopical-algebra/model-category-development/functorial-replacements.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Enriched Yoneda, weighted limits and Kan extension](../../../enriched-categories/development-route/enriched-yoneda-kan.md)

## Expansion

1. Enriched constant extension, zero evaluation, and the actual model adjunction.
2. The full derived comparison, its unit/counit and both-variable naturality.
3. Height-zero identity and replacement comparisons for the chosen groupoidal embedding.
4. Equivalence and finite-product compatibility, including the empty product.
5. The one-fold quasicategory/core comparison and the ordered higher-height zero evaluation.
6. Completion and the required projective/injective or Reedy replacement.

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), Algebraic & Geometric Topology 19 (2019), 533–655, [DOI:10.2140/agt.2019.19.533](https://doi.org/10.2140/agt.2019.19.533). §2.3.1 and Remark 2.13, pp. 556–557; §2.4.1–§2.4.2, Remark 2.15 and Lemma 2.16, pp. 558–559; Example 3.9, pp. 568–569.
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526), Advances in Mathematics 307 (2017), 147–223, [DOI:10.1016/j.aim.2016.11.014](https://doi.org/10.1016/j.aim.2016.11.014). The link is the author manuscript of the published paper. Definition A.1 and Lemma A.6 for full simplicial derived mapping spaces, and Example A.10 for the complete n-fold presentation.
- Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory*](https://emilyriehl.github.io/files/elements.pdf), Cambridge University Press, 2022, Definitions 12.1.8–12.1.10 and Lemma 12.1.12, pp. 361–362. For a Kan complex K and a quasi-category A, the one-fold enriched statement is core(Fun(K,A)) ≅ Fun(K,core(A)); it corroborates the groupoidal mapping-space interpretation.
