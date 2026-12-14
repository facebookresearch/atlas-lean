# Christensen–Hirshfeld–Moller: bisimilarity of basic parallel processes is decidable

In the communication-free fragment of CCS, with parallel composition instead of sequential composition, bisimilarity is again decidable while the linear-time equivalences are not.

**Theorem (Christensen, Hirshfeld and Moller, 1993).** Let a basic parallel process be given by a finite set of variables with guarded productions over parallel composition and choice, without communication, interpreted as a transition system on multisets of variables. Then strong bisimilarity of basic parallel processes is decidable. As for context-free processes, the proof constructs a finite base whose congruence closure under parallel composition is bisimilarity, using the fact that bisimilarity is a congruence with respect to parallel composition and that the relation is determined by finitely many pairs. Language equivalence and trace equivalence for the same class are undecidable.

## Expansion

A formalization needs the syntax and multiset semantics of basic parallel processes, bisimilarity, and the notion of a bisimulation base closed under parallel composition. A key ingredient is that bisimilarity on multisets is a congruence for multiset union, which permits reducing an arbitrary pair to a finite set of generators.

Decidability follows again by running semi-decision procedures for bisimilarity and its complement in parallel, with the finiteness of the base guaranteeing termination on bisimilar pairs.

Key unstated prerequisites needed before this node is ready for formalization:

- Basic parallel processes with multiset configurations and their transition semantics.
- Congruence of bisimilarity for parallel composition and the resulting notion of a finite base.
- Dickson's lemma or an equivalent well-quasi-ordering argument bounding the search for a base.

## Depends on

- [Complete axiomatization of strong bisimilarity for finite CCS](../../process-algebra-laws/complete-axiomatization-of-strong-bisimilarity.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](../to-hom-weak-bisimilarity.md)
- [Complete axiomatization of strong bisimilarity for finite CCS](../../process-algebra-laws/complete-axiomatization-of-strong-bisimilarity.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- S. Christensen, Y. Hirshfeld and F. Moller, Bisimulation equivalence is decidable for basic parallel processes, CONCUR 1993, Lecture Notes in Computer Science 715, Springer, 143–157, [https://doi.org/10.1007/3-540-57208-2_11](https://doi.org/10.1007/3-540-57208-2_11) (main theorem).
