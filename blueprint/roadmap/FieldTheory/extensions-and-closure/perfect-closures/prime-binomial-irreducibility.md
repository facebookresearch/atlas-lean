# Irreducibility of prime-degree binomials

For any field k, prime p and a∈k, X^p−a is irreducible in k[X] if and only if a is not a p-th power in k. There is no restriction on the characteristic of k.

## Proof sketch

For the no-root direction choose an irreducible factor g of degree d. The norm of its adjoined root satisfies N(r)^p=a^d. If d<p, coprimality of d and p forces a to be a p-th power; hence d=p and g is associated to X^p−a. Conversely a p-th root gives a proper linear factor. This is the actual prime-binomial norm proof, independent of a roots-of-unity hypothesis.

## Sources

- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/KummerPolynomial.lean), 98–128; canonical name, not the deprecated alias.
