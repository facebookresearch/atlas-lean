# The category of commutative Hopf algebras — definition

Over a commutative ring $R$, an object is a commutative unital associative $R$-algebra $A$ with a coassociative comultiplication $\Delta:A\to A\otimes_R A$ and a counit $\varepsilon:A\to R$. Both are unital $R$-algebra homomorphisms. Applying the counit to either tensor factor after comultiplication recovers the identity of $A$. The antipode is an $R$-linear map $S:A\to A$ that is a two-sided convolution inverse of the identity: applying $S$ to either factor after $\Delta$ and then multiplying gives the unit map composed with $\varepsilon$. Morphisms are bialgebra homomorphisms (algebra maps respecting $\Delta$ and $\varepsilon$), with the usual identities and composition.

Source: Mathlib, [`CommHopfAlgCat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/CommHopfAlgCat.lean#L30 "CommHopfAlgCat").
