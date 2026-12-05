# Torsion classes give principal positive ideal powers

If a Dedekind domain $R$ has torsion ideal class group, every nonzero ideal $I$ has a positive principal power $I^h=tR$ with $h\ge1$ and $0\ne t\in R$.

## Proof sketch

Choose a positive exponent killing $[I]$. The ideal-class map preserves powers, and the trivial-class criterion makes $I^h$ principal. This ideal is nonzero, so a generator $t$ is nonzero.

## Depends on

- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

- [An ideal class is trivial exactly when the ideal is principal](principal-ideal-class-criterion.md)

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ClassGroup/Basic.lean#L400), ClassGroup.mk0_eq_one_iff, with multiplicativity of ClassGroup.mk0; the positive-power argument is explicit.
