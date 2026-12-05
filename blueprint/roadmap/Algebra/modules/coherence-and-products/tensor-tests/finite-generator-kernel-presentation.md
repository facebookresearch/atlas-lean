# Finite-generator kernel-presentation data

Let $R$ be a semiring and $M$ an additive commutative monoid with a left $R$-semimodule structure. The predicate requires a finite subset $s\subset M$ spanning $M$ and a finitely generated kernel for the linear-combination map $R^{(s)}\to M$. This is the exact kernel-based presentation predicate; its identification with ordinary finite presentation is used below for rings and additive groups.

## Native scope

The exact pinned declaration is `Module.FinitePresentation`. Its full signature is:

```lean
Module.FinitePresentation.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M] [Module R M] : Prop
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.FinitePresentation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L68), complete declaration and implementation.
