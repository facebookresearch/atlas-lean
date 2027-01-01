# A ring with identity and a prime number of elements is isomorphic to the integers modulo that prime

Let $p$ be a [prime number](../../../NumberTheory/primes-primality/prime-number.md) and let $R$ be a [ring with identity](../ring-with-identity.md) $1_R$ that has exactly $p$ elements. Multiplication in $R$ is not assumed to be commutative. Then the map that sends the residue class of each integer $a$ to $a\cdot 1_R$ is well defined and is an isomorphism of rings from the ring of integers modulo $p$ onto $R$.

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ZMod.ringEquivOfPrime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/Basic.lean#L417 "ZMod.ringEquivOfPrime").
