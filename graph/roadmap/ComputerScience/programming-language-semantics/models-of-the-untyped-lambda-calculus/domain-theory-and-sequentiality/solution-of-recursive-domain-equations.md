# Smyth–Plotkin: the category-theoretic solution of recursive domain equations

Domain equations are solved by a colimit construction: in a category of embedding-projection pairs, the initial algebra and the final coalgebra of a locally continuous functor coincide.

**Theorem (Smyth and Plotkin, 1982).** Let $\mathcal{K}$ be an O-category (a category enriched over complete partial orders with least elements, with composition continuous) that has an initial object and colimits of $\omega$-chains of embeddings, and let $F : \mathcal{K} \to \mathcal{K}$ be a locally continuous functor, that is, one acting continuously on each hom-cpo. Then the colimit $D$ of the $\omega$-chain of embeddings obtained by iterating $F$ from the initial object carries an isomorphism $F(D) \cong D$ which is simultaneously the initial $F$-algebra and the final $F$-coalgebra; the colimit of embeddings is also the limit of the corresponding projections. The theorem applies to mixed-variance functors by passing to the category whose morphisms are embedding-projection pairs, which yields canonical solutions of equations such as $D \cong [D \to D]$.

## Expansion

A formalization needs O-categories, embedding-projection pairs and the basic lemma that a colimit of embeddings is a limit of projections, together with local continuity of the functor. The construction then builds the $\omega$-chain, takes its colimit, and verifies the universal properties: initiality is proved by constructing the unique algebra morphism as the limit of its finite approximations, and finality dually.

For mixed-variance functors the formalization must pass to the subcategory of embeddings and show that the functor lifts to it, which is where the symmetry of embedding-projection pairs is used.

Key unstated prerequisites needed before this node is ready for formalization:

- O-categories, embedding-projection pairs, and the lemma that colimits of embeddings are limits of projections.
- Local continuity of a functor and its lifting to the category of embeddings for mixed-variance equations.
- The construction of the inverse limit and the verification of initiality and finality.

## Depends on

- [Conjugation of ω-Scott-continuous maps](../../../../Order/fixed-points-domain-theory/embedding-projection-pairs/arrow-map.md)

## Proof depends on

- [Conjugation of ω-Scott-continuous maps](../../../../Order/fixed-points-domain-theory/embedding-projection-pairs/arrow-map.md)
- [Kleene's fixed-point theorem for pointed dcpos](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/map-i-sup-iterate-bot.md)
- [Scott's D-infinity is isomorphic to its function space](../../domain-theoretic-models/scott-s-d-infinity-is-isomorphic-to-its.md)

## Sources

- M. B. Smyth and G. D. Plotkin, "The category-theoretic solution of recursive domain equations", SIAM Journal on Computing 11(4), 1982, 761–783, [https://doi.org/10.1137/0211062](https://doi.org/10.1137/0211062) (Sections 3–5 — O-categories, the basic lemma and the initial-algebra/final-coalgebra solution).
