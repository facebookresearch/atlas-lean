# One exponent for an entire algebra

Let $K$ be a commutative ring with identity and $L$ an associative unital $K$-algebra with structure map $i:K\to L$. Put $q=\max(\operatorname{char} K,1)$. The algebra **has a uniform exponent** if there is a natural number $e$ such that

$$\forall a\in L,\qquad a^{q^e}\in i(K).$$

The same $e$ must work for every $a$; the element of $K$ mapping to $a^{q^e}$ may depend on $a$. If such an $e$ exists, the least one is the exponent of the algebra over $K$. This condition uses the image of the structure map, so it does not require that map to be injective. Neither ring needs to be a field, and $L$ need not be commutative.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.HasExponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Exponent.lean#L52 "IsPurelyInseparable.HasExponent").
