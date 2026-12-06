# The simplicially enriched Yoneda lemma

Let A be a small category enriched in simplicial sets, let a be an object, and let F:A →
sSet be an enriched functor. Evaluation at the identity gives an isomorphism of
simplicial sets Nat_sSet(A(a,−),F) ≅ F(a), natural in a and F. In particular, the
enriched Yoneda embedding is fully faithful.

## Proof sketch

Define the simplicial object of natural transformations as the equalizer of products of
the mapping objects. The action of F defines a cone from F(a), and evaluation at the
identity gives the unique inverse factorization of any other cone.

## Depends on

- [Simplicial category](../coherent-nerve-and-enrichment/simplicial-category.md)
- [Simplicial set](../../../simplicial-set.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Appendix A, Definition A.3.8 and Theorem A.3.11, pp.399–400.
- G. M. Kelly, Basic Concepts of Enriched Category Theory, London Mathematical Society Lecture Note Series 64 (1982), TAC reprint 10 (2005) — [checked edition](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), §2.4, strong enriched Yoneda lemma and Yoneda embedding.
