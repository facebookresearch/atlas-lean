# Patching natural transformations from Euclidean open sets

Let E be a Grothendieck topos and let Mf be the category of real smooth,
Hausdorff, second-countable manifolds without boundary. Let mf ⊆ Mf be the full
subcategory of open subsets of the spaces ℝⁿ, n ≥ 0, with inclusion h. Let
F, G: Mf → E be functors such that F takes every open cover of a manifold to a
jointly epimorphic family in E and preserves transversal pullbacks, including
the terminal object.

Then every natural transformation λ: F ∘ h ⇒ G ∘ h extends uniquely to a
natural transformation F ⇒ G. No hypothesis on G is needed beyond being a
functor; the proof uses that each representable Hom_E(−, G(M)) is a sheaf for
the canonical topology of E.

## Depends on

- [Well-adapted model](well-adapted-model.md)
- [C^n manifolds with corners](../../../differential-topology/smooth-manifolds-with-boundary-and-corners/is-manifold.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)
- [Grothendieck topology](../../../../CategoryTheory/sites-and-sheaves/grothendieck-topology.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series
  333, Cambridge University Press, 2006, Lemma III.4.3 and the parenthetical
  proof following it; jointly epic families are the coverings of the canonical
  topology, as recalled after Axiom C.
  [Author's second-edition text](https://users-math.au.dk/kock/sdg99.pdf).
