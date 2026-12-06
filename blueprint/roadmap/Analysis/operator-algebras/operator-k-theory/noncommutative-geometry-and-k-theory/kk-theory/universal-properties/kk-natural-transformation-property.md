# Higson’s natural-transformation property

Let A be a separable complex C*-algebra and F a covariant functor from separable complex
C*-algebras and *-homomorphisms to abelian groups. Assume F is homotopy invariant,
compact-stable, and split exact. Evaluation at 1_A gives a bijection
Nat(KK₀(A,−),F)≅F(A). Equivalently every x∈F(A) determines exactly one natural
transformation η with η_A(1_A)=x.

## Proof sketch

Normalize to quasihomomorphisms. Use the double-split pullback algebra A_φ and the
difference of its two sections to define the action on F; stability removes the compact
factor. Check homotopy and degenerate-addition independence. This is the input to
associativity, not the later categorical characterization.

## Depends on

- [The Kasparov groups](kk-groups.md)
- [Functoriality of the KK groups](kk-functoriality.md)

## Proof depends on

- [Normalization to quasihomomorphism cycles](../cycles-and-pictures/kk-cycle-normalization.md)
- [Homotopy invariance of KK](kk-homotopy-invariance.md)
- [Compact stability of KK](kk-stability.md)
- [Split exactness of KK](kk-split-exactness.md)
- [Normalization into the special multiplier subalgebra](../cycles-and-pictures/higson-special-cycle-normalization.md)

## Sources

- Nigel Higson, A characterization of KK-theory, Pacific Journal of Mathematics 126(2) (1987), 253–276 — [checked edition](https://msp.org/pjm/1987/126-2/pjm-v126-n2-p04-s.pdf), Definitions 3.3–3.4, Theorem 3.5, Lemma 3.6, Theorem 3.7 and proof, pp.266–268.
