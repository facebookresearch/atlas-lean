# The finite-length Witt-vector ring structure

For a prime p, n≥0 and a commutative ring R, $W_{p,n}(R)$ carries the canonical commutative-ring structure with the first-n-coordinate Witt operations. At n=0 its underlying one-element type gives the zero ring.

## Proof sketch

Extend any finite record with zero coefficients to obtain a full Witt vector. The first-n-coordinate surjection preserves every ring operation, so it transports the commutative-ring laws to the truncated records.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Truncated.lean), instCommRing 269–273; truncateFun_surjective 216–217; preservation 222–257.
