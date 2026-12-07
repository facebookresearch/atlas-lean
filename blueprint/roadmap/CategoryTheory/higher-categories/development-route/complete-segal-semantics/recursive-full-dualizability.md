# Recursive full dualizability on actual cells

Define full dualizability using cells in the correct iterated hom objects, keeping ambient height, cell height and remaining depth separate. A specified adjunction contains the adjoint, its unit and counit, and both triangle equations. Retain both left and right adjoints and recursive adjunctibility of every unit/counit witness, including all four primitive branches.

When comparing the witness predicate with published adjunctibility, retain the required closure under iterated left and right adjoints at the same cell height. Johnson-Freyd–Scheimbauer's term “adjunctible” includes that closure. A finite list of primitive adjoints is not identified with their predicate merely by naming it; construct the closure and mates comparisons on the stated cells.

## Depends on

- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Duals predicates on higher categorical cells](target-duals-predicate.md)

## Expansion

1. The zero-depth convention, height-one and height-two reductions, and the first higher recursion.
2. The four primitive unit/counit branches in their correct decreasing-height hom objects.
3. Adjoint closure and coherent comparison of adjoint, duality and composition choices.
4. Comparison with the published Lurie, Schommer-Pries and Johnson-Freyd–Scheimbauer conventions.
5. The implication from the target-duals predicate to full dualizability of objects.
6. Mates constructions for every simplification that removes a separate witness branch.

## Recursive object predicate and ambient dimension two

Set FD₀(C,x)=True as the zero-depth convention. At positive depth, retain an actual monoidal duality witness with both snakes, together with the required recursively adjunctible evaluation and coevaluation. Both trees retain all primitive unit/counit descendants and the adjoint closure used in the comparison with published full dualizability. This object predicate is distinct from a global target-duals predicate.

For a symmetric monoidal (∞,2)-category, prove Lurie's evaluation-only criterion: an object is fully dualizable exactly when it has a dual and evaluation has both a left and a right adjoint. Construct coevaluation's adjunctions from the evaluation adjoints and the Serre automorphism, with their units, counits and both triangles, before using this two-dimensional simplification. The all-height definition retains both trees.

## References

- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), Current Developments in Mathematics 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Definitions 2.3.6, 2.3.13 and 2.3.16, pp. 182–185; Claim 2.3.19 and Definition 2.3.21, pp. 185–186; Proposition 4.2.3 and its proof, p. 255, for the dimension-two evaluation-only criterion.
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526), Advances in Mathematics 307 (2017), 147–223, [DOI:10.1016/j.aim.2016.11.014](https://doi.org/10.1016/j.aim.2016.11.014). The link is the author manuscript of the published paper. §7, the recursive adjunctibility and n-dualizability definitions immediately before Theorem 7.6; Remark 7.8 for ambient/remaining depth; Lemma 7.11 for the unit/counit branch and mates comparisons.
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/pdf/1308.3574), Topology and Field Theories, Contemporary Mathematics 613 (2014), 111–176, [DOI:10.1090/conm/613/12237](https://doi.org/10.1090/conm/613/12237), Definitions 7.1 and 7.3–7.5 and §7.1.
