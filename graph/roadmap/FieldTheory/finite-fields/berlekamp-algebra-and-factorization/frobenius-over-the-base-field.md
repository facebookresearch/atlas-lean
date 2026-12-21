# The cardinal-power endomorphism of a finite-field algebra

Let $F$ be a field with $q$ elements, and let $A$ be a commutative ring with an $F$-algebra structure. The Frobenius **over $F$** is the $F$-algebra endomorphism $A\to A$ that takes $z$ to $z^q$. Thus it preserves addition and multiplication and fixes the image of the specified scalar map. No field, domain or reducedness condition is imposed on $A$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), Theorem 19.7 and the following paragraph, p. 512, including the trivial algebra in the proof.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FiniteField.frobeniusAlgHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L333 "FiniteField.frobeniusAlgHom").
