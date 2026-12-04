# Extension of homomorphisms from a perfect closure

For a commutative ring R of prime characteristic p and a perfect commutative semiring S of characteristic p, restriction along R→PerfectClosure(R,p) is a bijection between homomorphisms PerfectClosure(R,p)→S and homomorphisms R→S.

## Construction

Extend a homomorphism on the representative (n,a) by applying the inverse Frobenius of S n times to the image of a. Frobenius compatibility proves independence of representatives and preserves addition and multiplication; checking representatives proves that extension and restriction are inverse.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean), PerfectClosure.lift424–449; of385–392 and iterate_frobenius_mk416–422.
