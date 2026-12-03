# The unbounded injective model structure

For a Grothendieck abelian category A, unbounded cochain complexes admit a cofibrantly
generated model structure with monomorphisms as cofibrations and quasi-isomorphisms as
weak equivalences. Every complex is cofibrant.

## Proof sketch

Beke identifies Grothendieck abelian categories with locally presentable AB5 categories,
obtains a set generating monomorphisms, and checks accessibility of quasi-isomorphisms
via the homology functor. Smith’s theorem constructs the model structure. Applying
monomorphism cofibrations to 0→C makes every C cofibrant.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [Grothendieck abelian categories](grothendieck-abelian-category.md)
- [Quasi-isomorphisms of homological complexes](quasi-isomorphism-of-complexes.md)

## Sources

- Beke, “Sheafifiable homotopy model categories, ” Mathematical Proceedings of the Cambridge Philosophical Society 129 (2000), 447–473 — [checked edition](https://doi.org/10.1017/S0305004100004722), Propositions 3.10 and 3.13, Theorem 1.7 and Proposition 1.12.

## Expansion

The unbounded model construction requires these source proof supports.

1. Prove local presentability of a Grothendieck abelian category and of its category of cochain complexes indexed by $\mathbb Z$.
2. Construct a small set of morphisms generating the monomorphisms under pushout, transfinite composition and retracts.
3. Prove accessibility of the quasi-isomorphisms through homology, closure of trivial cofibrations under the required constructions, and the trivial-lifting condition in Smith's recognition theorem.
4. Apply the recognition theorem with these actual classes to construct the unbounded injective model structure.

The Grothendieck-category and quasi-isomorphism predicates specify the statement inputs. They do not establish these model-recognition hypotheses. A bounded-below injective model does not supply the unbounded construction.
