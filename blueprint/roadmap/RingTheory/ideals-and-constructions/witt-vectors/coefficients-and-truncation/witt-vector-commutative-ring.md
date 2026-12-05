# The p-typical Witt-vector ring structure

For a prime p and a commutative ring R, the coefficient records W_p(R) carry the canonical commutative-ring structure whose operations are the integral Witt-polynomial operations.

## Proof sketch

The ghost-polynomial identities prove the ring laws first over rational polynomial rings, where the ghost map is bijective. Inject the integral polynomial ring into the rational one, then transport the laws through the coefficientwise counit surjection to R.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Basic.lean), Ring proof 173–247, especially instCommRing 243–247.
