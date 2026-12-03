# Quillen codimension inclusions vanish on K-groups

Let A be a semilocal localization at finitely many primes of a smooth finite-type algebra over any field. For p,n≥0, the inclusion M^(p+1)(A)→M^p(A) induces zero on Quillen K_n. This is a group-level assertion.

## Proof sketch

Work componentwise in a smooth domain. A coherent codimension-(p+1) object is killed by a nonzero divisor t, so it is a codimension-p module over R/t. Apply the geometric presentation. Set C=R⊗_B0(R/t); it is finite over R and smooth of relative dimension1 over R/t near the finite preimage of the semilocal primes. The section ideal is locally principal there; semilocal rank-one triviality and finite-map shrinking give f with I_f≅C_f and C_f flat over R/t. The characteristic exact-functor sequence, flat pullback and finite pushforward keep all terms in M^p(R_f). Additivity makes the induced group map zero because the first two functors are isomorphic. Filtered exact-category K passes from neighborhoods/divisors to A. The empty-divisor and zero-dimensional components contribute nothing. The original geometric presentation works over finite fields as well, so no unsupported uniform spectrum null-homotopy is inferred from an element-transfer argument.

## Depends on

- [Quillen G-theory of a noetherian scheme](../quillen-g-theory.md)

## Proof depends on

- [Quillen geometric presentation over an arbitrary field](quillen-geometric-presentation-lemma.md)
- [The characteristic exact-functor sequence](quillen-characteristic-exact-functor-sequence.md)
- [Flat pullback preserves codimension support](coherent-support-flat-pullback.md)
- [Finite pushforward preserves codimension on equal-dimensional schemes](coherent-support-finite-pushforward.md)
- [Quillen K-groups commute with filtered exact-category colimits](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/quillen-exact-k-filtered-colimits.md)
- [Waldhausen additivity before Morita normalization](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/raw-waldhausen-additivity.md)
- [Quillen and Waldhausen K-theory of an exact category agree](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/exact-quillen-waldhausen-comparison.md)

## Sources

- D. Quillen, Higher Algebraic K-Theory: I, in Algebraic K-Theory I, Lecture Notes in Mathematics341, Springer,1973,85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Theorem5.11 and complete proof,Lemma5.12,printed132–134.
- C. Weibel, The K-book, Graduate Studies in Mathematics145, AMS,2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V Theorem9.6 and Proposition9.6.1; the infinite-field linear variant9.6.2 is not used as the all-field lemma.
