# The field structure on the perfect closure

For a field k of prime characteristic p, the canonical quotient PerfectClosure(k,p) has its canonical field structure.

## Proof sketch

The quotient ring operations are computed after moving representatives to a common Frobenius level. Inversion sends (n,a) to $(n,a^{-1})$; this respects the defining relation, and the nonzero inverse law is checked on representatives. Combine the resulting division-ring and commutative-ring structures.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean), Field section469–500, especially instDivisionRing483–493 and instField496–498; ring quotient construction114–378.
