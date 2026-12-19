# Higher-category semantics of complete Segal models

This chapter connects actual higher cells to hom objects, bicategories, universal cores, functors, adjunctions and dualizability. The constructions use the same specified complete Segal models and preserve their individual objects, cells, boundaries and comparison maps. One-fold and higher-height results have their own hypotheses and source ranges.

Start with the hom and core constructions. The minimal Γ-operations and actual adjunctions give object duality and recursive full dualizability. Functor semantics and structured comparisons then support invariant cores, dependent families, Picard objects and categorical actions.

## Hom, core and functor semantics

- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Constant diagrams are left adjoint to evaluation at a terminal object](constant-diagrams-and-zero-evaluation.md)
- [Constant diagrams and zero evaluation form a Quillen adjunction](zero-evaluation-is-right-quillen.md)
- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)
- [The maximal core preserves equivalences and products](maximal-core-preserves-equivalences-and-products.md)
- [Functors from a Kan complex into the core of a quasicategory](functors-from-kan-complexes-to-quasicategory-cores.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Functorial bicategory extraction and replacement invariance](functorial-bicategories.md)

## Adjunctions and dualizability

At positive height $N$, distinguish three uses of dualizability:

- A condition on a **target**: Schommer-Pries tests the cells of dimensions $0$ through $N-1$, using level $k-1$ for a $k$-cell of positive dimension. See C. Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/pdf/1308.3574v1), *Contemporary Mathematics* 613 (2014), author version v1, Definitions 7.3–7.5 and §7.1 (pp. 21–22).
- A condition on an **object**: membership up to equivalence in the fully dualizable part $C^{\mathrm{fd}}$ of a symmetric monoidal target $C$. See J. Lurie, [*On the Classification of Topological Field Theories*](https://intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), *Current Developments in Mathematics* 2008, Claim 2.3.19 and Definition 2.3.21 (pp. 185–186).
- The **depth** of the object test: the objects of $C^{\mathrm{fd}}$ require $N$-dualizability, not merely a smaller depth $n$. See T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, §7 before Theorem 7.6 and Remark 7.8 (pp. 37–38).

### Witnesses and criteria

- [Prerequisites for object duality](duality-data/README.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Duals predicates on higher categorical cells](target-duals-predicate.md)
- [Comparison of adjoints at a fixed cell](adjoint-choice-comparison.md)
- [Recursive adjunctibility of a cell](recursive-adjunctibility.md)
- [Recursive full dualizability on actual cells](recursive-full-dualizability.md)
- [Full dualizability of objects in a target with duals](target-duals-imply-full-dualizability.md)
- [Two stages of adjunctibility by mates](adjunctibility-by-mates.md)
- [Adjoints of evaluation and coevaluation twisted by the Serre automorphism](serre-twisted-adjoints.md)
- [The evaluation criterion for full dualizability in dimension two](evaluation-criterion.md)
- [Relative lifting of full-dualizability witnesses](relative-witness-lifting.md)
- [Fully dualizable Kan cores and structured preservation](fully-dualizable-core.md)

## Symmetric monoidal structures and functors

- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Completion preserves special Γ diagrams](gamma-completion.md)
- [Truncation and extension of symmetric monoidal Segal spaces](gamma-truncation-extension.md)
- [The image of an adjunction under a pseudofunctor](pseudofunctor-adjunctions.md)
- [Strong symmetric monoidal functors of complete Segal models](gamma-strong-functors.md)
- [Symmetric monoidal targets for strong, lax and oplax transformations](gamma-transformation-targets.md)
- [Higher symmetric monoidal transformations with fixed boundaries](gamma-higher-transformations.md)

## Recognition and structured comparisons

- [Dwyer–Kan recognition for higher Segal models](higher-dwyer-kan-recognition.md)
- [Coherent nerves and semantic comparisons](enriched-nerve-semantic-bridges.md)
- [Model comparisons preserving higher categorical semantics](semantic-presentation-comparisons.md)

## Families and structured variants

- [Straightening and base change for dependent families](straightening-dependent-families.md)
- [Picard cores, group completion and connective spectra](picard-cores-spectra.md)
- [Serre automorphisms, categorical actions and fixed points](serre-actions-fixed-points.md)

## Model and coherence boundaries

Scalar enrichment, cartesian functor closure and a symmetric monoidal functor presentation are distinct constructions. A presentation change carries its designated weak class and actual comparison maps. Individual one-morphisms remain objects of hom categories. Finite adjunction witnesses retain both triangles; coherent walking extensions state their fixed-boundary hypotheses. Recursive dualizability retains all four unit/counit branches, and relative lifting keeps the fixed object and every earlier witness stage. Picard objects require tensor invertibility. Categorical tangential actions carry their full coherence before comparison with geometric framing changes.
