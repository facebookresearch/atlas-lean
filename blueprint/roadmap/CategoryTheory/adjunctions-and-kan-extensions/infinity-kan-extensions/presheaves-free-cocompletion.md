# Presheaves are the free small-colimit completion

For a small infinity-category C and an infinity-category E admitting small colimits, restriction along Yoneda gives an equivalence Fun^L(P(C),E) ≃ Fun(C,E), where Fun^L denotes the full infinity-category of functors preserving small colimits.

## Proof sketch

The source constructs left Kan extension along Yoneda using the small category of representables over each presheaf; only colimits in the original universe are needed, although the presheaf category itself is larger. The left Kan extension is colimit-preserving. Full faithfulness of Yoneda makes the unit an equivalence, and the source equivalence between these left Kan extensions and colimit-preserving functors supplies the counit.

## Depends on

- [Space-valued presheaves on a small infinity-category](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)
- [The higher Yoneda embedding](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-embedding.md)
- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Functor objects into quasi-categories are quasi-categories](../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)

## Proof depends on

- [Left Kan extension along Yoneda uses small diagram categories](yoneda-left-kan-extension.md)
- [The higher Yoneda embedding is fully faithful](../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Colimits in functor infinity-categories are pointwise](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 5.1.5.6, proof via Corollary 4.3.2.16 and Lemma 5.1.5.5.
