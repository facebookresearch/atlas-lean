# Abstract nonsense: reasoning with structure

*Abstract nonsense* is an affectionate, informal name for arguments that follow from general categorical structure rather than from the internal description of a particular object. It is a method of reasoning, not a separate theorem or a synonym for higher category theory. The Yoneda lemma is a central tool, but universal properties, naturality, functoriality, adjunctions, and limits and colimits all belong to the same toolkit.

## Before you start

Work in a locally small category, with the indicated universal constructions assumed to exist. Read the definitions of [category](../category.md), [functor](../functor.md), and [natural transformation](../natural-transformations-and-natural-isomorphisms/natural-transformation.md). The [foundational curriculum](../curriculum/README.md) gives the reading order. These arguments already appear in a first course; enriched and higher-categorical versions require additional structure and coherence.

## The toolkit

1. **Use a universal property instead of a construction.** A [terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md) is characterized by a unique morphism to it from each object. If $T$ and $T'$ are terminal, the unique arrows $u:T\to T'$ and $v:T'\to T$ satisfy $v\circ u=1_T$ and $u\circ v=1_{T'}$ by uniqueness. Thus terminal objects are uniquely isomorphic, without inspecting their elements.
2. **Describe an object by maps into or out of it.** A coproduct $A\amalg B$, when it exists, is characterized by the natural bijection

    $$
    \operatorname{Hom}(A\amalg B,X)\cong\operatorname{Hom}(A,X)\times\operatorname{Hom}(B,X).
    $$

    Products have the dual property for maps *into* the product. See the [limits and colimits curriculum](../../limits-and-colimits/curriculum/README.md).
3. **Use Yoneda to turn natural data into a morphism.** For a locally small category, a natural transformation $\operatorname{Hom}(-,A)\Rightarrow\operatorname{Hom}(-,B)$ is uniquely induced by a morphism $A\to B$. A natural isomorphism of these representable functors therefore gives an isomorphism $A\cong B$. The covariant form is the [Yoneda lemma](../representable-functors-and-the-yoneda-lemma/yoneda-lemma.md); the [representability unit](../curriculum/README.md#representability-and-yoneda) covers both variances and full faithfulness. The word *natural* is essential: unrelated bijections of hom-sets do not supply the conclusion.
4. **Let uniqueness prove functoriality and commuting diagrams.** If a universal property specifies each comparison map, prove that the proposed identity or composite has the same defining composites with the universal maps. Uniqueness then identifies it with the required comparison map. This is how universal constructions acquire maps between them; it does not mean that every diagram commutes automatically.
5. **Package a family of universal properties as an adjunction.** An [adjunction](../../adjunctions-and-kan-extensions/adjoint-functors/adjunction.md) $F\dashv G$ gives bijections

    $$
    \operatorname{Hom}(F C,D)\cong\operatorname{Hom}(C,G D),
    $$

    natural in both variables. Units, counits, and the triangle identities are equivalent ways to organize this data. Naturality, not just objectwise bijectivity, makes the universal constructions compatible.
6. **Transport a universal property through an adjunction.** A right adjoint [preserves limits](../../adjunctions-and-kan-extensions/preservation-of-limits-and-colimits-by-adjoints/right-adjoints-preserve-limits.md): maps into the image of a limiting object correspond, by adjunction, to maps into the original limit, hence to compatible cones. Applying the adjunction componentwise identifies these with cones over the image diagram. This proves the universal property of the image cone without describing its elements. Dually, left adjoints preserve colimits.

7. **Use duality and diagram chasing deliberately.** Reverse every arrow, composition, and hypothesis to obtain a dual argument; for example, the terminal-object argument becomes the initial-object argument. In a commutative diagram, replace a composite by an equal path, and cancel a morphism only when an appropriate monomorphism or epimorphism hypothesis permits it. Riehl's Preface and §1.6 explicitly include these techniques under the informal name *abstract nonsense*.

## Exercises

- Prove uniqueness up to unique isomorphism of initial objects and of products with their projections. Explain why the compatibility with the projections is part of the uniqueness statement.
- Construct the map $A\times B\to A'\times B'$ induced by two morphisms, then prove the identity and composition laws using only the product universal property.
- Recover the morphism $A\to B$ from a natural transformation $\operatorname{Hom}(-,A)\Rightarrow\operatorname{Hom}(-,B)$ by evaluating at $1_A$; use naturality to recover every other component.
- Prove that two left adjoints to the same functor are naturally isomorphic. Contrast a chosen isomorphism of objects with a natural isomorphism of functors.

## What the slogan does not license

- State existence and size hypotheses: a category need not have the limits or colimits used in an argument.
- Distinguish equality, isomorphism, and equivalence of categories. A universal property usually determines an object up to an isomorphism compatible with specified data, not literal equality.
- Keep variance straight: maps into an object and maps out of it are different functors.
- Do not replace naturality, coherence, or a universal property with a suggestive diagram. Each is mathematical data or a condition to prove.
- Do not transfer element-based intuition without checking it: a monomorphism or epimorphism need not mean an injective or surjective underlying function in every category.

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot: Preface and §1.6 (the phrase and diagram chasing), §§2.1–2.3 (representability and Yoneda), §§3.1–3.2 (universal properties of limits and colimits), and §§4.1–4.5 (adjunctions and preservation of limits and colimits).
- Tom Leinster, *Basic Category Theory*, Cambridge University Press, 2014, Chapters 2, 4, 5, and 6: adjunctions, representables, limits, and their relationships. [arXiv version](https://arxiv.org/abs/1612.09375v2).
