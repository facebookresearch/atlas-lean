# The category of Hopf algebras

Over a commutative ring $R$, an object is a unital associative $R$-algebra $A$ with a coassociative comultiplication $\Delta:A\to A\otimes_R A$ and a counit $\varepsilon:A\to R$. Both are unital $R$-algebra homomorphisms. Applying the counit to either tensor factor after comultiplication recovers the identity of $A$. The antipode is an $R$-linear map $S:A\to A$ that is a two-sided convolution inverse of the identity: applying $S$ to either factor after $\Delta$ and then multiplying gives the unit map composed with $\varepsilon$. Morphisms are bialgebra homomorphisms (algebra maps respecting $\Delta$ and $\varepsilon$), with the usual identities and composition.

## Idea

The antipode is the convolution inverse of the identity. Uniqueness of that inverse forces bialgebra homomorphisms between Hopf algebras to commute with antipodes; no extra morphism field is needed.

## Statements

- [The category of Hopf algebras — definition](statement.md) (`HopfAlgCat`)
