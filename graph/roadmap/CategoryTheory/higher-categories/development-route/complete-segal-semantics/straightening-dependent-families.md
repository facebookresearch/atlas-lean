# Straightening and base change for dependent families

Construct one-fold straightening and unstraightening for the marked Cartesian fibration model and its functor families. Retain the actual adjunction, derived unit and counit, and natural base-change comparisons. Use opposites for the cocartesian orientation.

## Depends on

- [Cocartesian fibration](../../../../Topology/not-yet-classified/categorical-cocartesian-sections/cocartesian-fibration.md)
- [Coherent nerves and semantic comparisons](enriched-nerve-semantic-bridges.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Coherent change of indexing and base](../../../../Topology/homotopical-algebra/model-category-development/indexed-base-change.md)
- [Simplicial categories and coherent nerve presentations](../../../../Topology/simplicial-homotopy-theory/development-route/simplicial-category-presentations.md)
- [Marked simplicial sets](../../../../Topology/simplicial-homotopy-theory/marked-simplicial-sets/marked.md)
- [The maximal marking functor](../../../../Topology/simplicial-homotopy-theory/marked-simplicial-sets/maximal.md)
- [Simplicially enriched diagrams of marked simplicial sets](../../../../Topology/not-yet-classified/enriched-diagram/enriched-diagram-category.md)
- [Quillen adjunctions](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)
- [Quillen equivalences](../../../../Topology/homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [The derived adjunction for chosen replacements](../../../../Topology/homotopical-algebra/the-derived-adjunction-of-the-original-separate/chosen-adjunction.md)
- [Mates under adjunctions](../../../adjunctions-and-kan-extensions/mates-base-change-and-beck-chevalley/mates-under-adjunctions/statement.md)
- [Restriction of enriched diagrams](../../../../Topology/not-yet-classified/enriched-diagram/enriched-diagram-restrict.md)
- [The enriched left Kan extension and restriction adjunction](../../../../Topology/not-yet-classified/enriched-left-kan-adjunction/adjunction.md)
- [Evaluation of enriched diagrams](../../../../Topology/not-yet-classified/enriched-diagram/enriched-diagram-evaluation.md)
- [Marked simplicial sets as objects over the point](../../../../Topology/not-yet-classified/coefficient-point-equivalence/coefficient-point-equivalence.md)

## Proof depends on

- [The derived unit in terms of the original unit](../../../../Topology/homotopical-algebra/the-derived-adjunction-of-the-original-separate/unit-original-word.md)
- [The derived counit in terms of the original counit](../../../../Topology/homotopical-algebra/the-derived-adjunction-of-the-original-separate/counit-original-word.md)
- [Quillen equivalence and invertibility of the derived unit and counit](../../../../Topology/homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence-iff-derived-unit.md)
- [Conjugation of a natural isomorphism of left adjoints](../../../adjunctions-and-kan-extensions/mates-base-change-and-beck-chevalley/iterated-mates-and-uniqueness-of-composite-right/conjugate-equiv-eq-right-adjoint-uniq-of.md)
- [Composition of enriched restriction functors](../../../../Topology/not-yet-classified/enriched-left-kan-composition/enriched-diagram-restrict-comp.md)
- [Marking of a pullback](../../../../Topology/not-yet-classified/pullback-marking-iff.md)
- [Evaluation under a cosmological biequivalence](one-fold-presentation-comparisons/cosmological-evaluation.md), for comparison of internal functor objects across presentations
- [Quillen presentation comparisons and coherence](../../../../Topology/homotopical-algebra/model-category-development/presentation-comparisons.md), for the derived adjunction and its composition constraints

## Source-specific criteria

### The one-fold marked adjunction

Write Coh(S) for the coherent simplicial category associated to S. Fix a small simplicial set S, a small simplicial category C, and a simplicial functor phi:Coh(S)->C-opposite. Use the Cartesian model on marked simplicial sets over S and the projective model on C-indexed marked simplicial sets.

HTT Theorem 3.2.0.1 constructs the adjunction St-phi left adjoint to Un-phi. It is Quillen for this data; it is a Quillen equivalence when phi is an equivalence of simplicial categories. Retain the original adjunction unit and counit and their derived comparison maps, using the appropriate replacements.

For the canonical index C=Coh(S)-opposite and identity phi, this identifies the Cartesian fibration model with the contravariant diagram model. Its interpretation as infinity-category-valued families uses HTT Proposition 4.2.4.4 with the appropriate universe-bounded C-chunk of the combinatorial simplicial marked-set model. In the cocartesian orientation, apply the theorem to opposites; the corresponding families are covariant. HTT Definition 3.3.2.2 records these two classification conventions. A different presentation retains its specified relative fibration/model comparison before transporting this statement.

### The actual base-change comparison

Let p:S'->S be a simplicial map and let phi'=phi composed with Coh(p). Let p! send a marked object over S' to the same object over S by composition, and let p* be its right adjoint, given by pullback.

HTT Proposition 3.2.1.4(2) gives the natural isomorphism St-phi composed with p! isomorphic to St-phi'. Its adjoint mate is the natural isomorphism p* composed with Un-phi isomorphic to Un-phi'. Part (3) gives the corresponding change-of-simplicial-index formula using left Kan extension and restriction.

For canonical indices, these formulas identify the pullback of an unstraightened family with the unstraightening of the family restricted along Coh(p)-opposite. Retain the actual mates and their naturality in the family and base map, and derive the comparison from these same adjunctions. Apply the dual formulas to cocartesian families.

The vertex case gives the fibre/evaluation comparison. In the marked model it factors through the point unstraightening functor U: the proof of HTT Lemma 3.2.3.2 identifies i-s* composed with Un-phi with U composed with evaluation at phi(s). Lemma 3.2.3.1 makes the point adjunction a Quillen equivalence. Thus express fibre/evaluation as the corresponding derived equivalence, retaining the point comparison and marking.

## Expansion

1. The specified one-fold marked Cartesian/projective adjunction and its cocartesian opposite.
2. Quillen equivalence under the simplicial-category equivalence hypothesis, with the original derived unit and counit.
3. The base-change and index-restriction isomorphisms and their actual adjoint mates.
4. Vertex pullback and the derived fibre/evaluation comparison with its point unstraightening functor.

## References

All PDF page indices refer to the linked author corrected copy of April 9, 2017.

- Lurie, *Higher Topos Theory*, Princeton University Press, Annals of Mathematics Studies 170 (2009), Theorem 3.2.0.1, printed pp.169–170 / author PDF pp.187–188. [Author corrected copy, April 9, 2017](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=187).
- HTT Proposition 3.2.1.4(2)–(3), printed pp.171–172 / author PDF pp.189–190: actual base-change and index-change isomorphisms. [PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=189).
- HTT Lemma 3.2.3.1 and the proof of Lemma 3.2.3.2, printed pp.188–189 / author PDF pp.206–207: point unstraightening and the fibre/evaluation comparison. [PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=206).
- HTT Definition 3.3.2.2, printed p.211 / author PDF p.229: Cartesian and cocartesian classification conventions. [PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229).
- HTT Proposition 4.2.4.4, printed p.258 / author PDF p.276: the simplicial-diagram/functor-category comparison with its combinatorial and C-chunk hypotheses. [PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276).
