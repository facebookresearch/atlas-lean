# A birational map of elliptic curves gives a group isomorphism after a translation

A birational map between elliptic curves over $k$, followed by the translation that moves the image of the origin back to the origin, is an isomorphism of the groups of $k$-points.

This node is still to be broken down: the statement is precise, but its proof rests on morphisms of curves and the degree-zero Picard group.

**Theorem.** Let $k$ be a field, let $E_1$ and $E_2$ be elliptic curves over $k$ with origins $O_1$ and $O_2$, and let $\phi:E_1\dashrightarrow E_2$ be a birational map defined over $k$. Then $\phi$ extends to a morphism $E_1\to E_2$ defined over $k$; put $Q=\phi(O_1)\in E_2(k)$. The map

$$
E_1(k)\to E_2(k),\qquad P\mapsto\phi(P)-Q
$$

is an isomorphism of groups.

## Depends on

None.

## Proof depends on

None.

## Expansion

Galbraith shows that a rational map to a projective curve is a morphism, that a morphism of elliptic curves sending origin to origin is a group homomorphism (through the induced map on degree-zero divisor classes), and that every rational map between elliptic curves is a group homomorphism followed by a translation. Applied to $\phi$ and to its inverse $\phi^{-1}$, this gives two homomorphisms $P\mapsto\phi(P)-Q$ and $P'\mapsto\phi^{-1}(P')-\phi^{-1}(O_2)$; composing them gives the identity up to the translations, which cancel, so each is bijective. A good expansion states the extension of rational maps from a smooth curve to a projective curve, the homomorphism property for origin-preserving morphisms, and this composition argument as separate pages.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Chapter 9: Theorem 9.2.1 (an origin-preserving morphism of elliptic curves is a group homomorphism), Definition 9.2.2 (translation maps) and Corollary 9.2.3 with its proof (a rational map between elliptic curves is a group homomorphism followed by a translation), pp. 167–168.
