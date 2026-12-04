# Real product compatibility with homomorphism classes

For graded real f:A→D and g:D→B, x∈KKO_0(A,D), y∈KKO_0(D,B), one has x⊗_D[g]=g_*x and [f]⊗_D y=f^*y.

## Proof sketch

The right formula is the coefficient-base-change product. For the left formula, first replace y by an involutive representative, then extend its representation unitaly to D^+, obtaining z with j^*z=y. Middle-algebra naturality gives [f]⊗_D j^*z=j_*[f]⊗_(D^+)z. The explicit unitization-module homotopy identifies j_*[f] with [j composed with f]. Since the extended representation is unital, D^+⊗_(phi^+)E_2 is now evenly unitarily E_2. Its operator F_2 satisfies the connection condition by graded pseudolocality, and the zero first operator makes the positivity condition automatic. The result is the source pullback f^*y. No full-module identification is used before this unital extension.

## Depends on

- [The zero-degree real Kasparov product](../products-and-functoriality/real-kasparov-product.md)
- [Real homomorphism classes and scalar units](real-star-homomorphism-kk-class.md)

## Proof depends on

- [Real cycle product with a coefficient homomorphism](real-product-coefficient-base-change.md)
- [Unitization of real homomorphism classes](real-homomorphism-unitization-comparison.md)
- [Involutive representatives of real Kasparov cycles](../modules-and-cycle-normalization/real-kasparov-involutive-normalization.md)
- [Naturality of real Kasparov products](../products-and-functoriality/real-kasparov-product-naturality.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, Cambridge University Press, 1998 — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition18.3.6, Examples18.4.2 and Proposition18.7.2, pp.171–173,179;19.9.7.
