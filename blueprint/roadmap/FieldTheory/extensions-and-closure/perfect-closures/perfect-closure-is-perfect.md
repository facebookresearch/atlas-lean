# Perfectness of the perfect closure

For a field k of prime characteristic p, PerfectClosure(k,p) is a perfect field.

## Proof sketch

Shifting a representative (n,a) to (n+1,a) supplies its p-th root. Frobenius is injective for this field, hence bijective; the formal PerfectRing-to-PerfectField argument gives separability of irreducible polynomials.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean), PerfectClosure.instPerfectField500; perfect-ring construction395–413.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Perfect.lean), PerfectRing.toPerfectField291–298.
