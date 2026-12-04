# Finite generation gives a finite free surjection

For any semiring $R$ and finitely generated left $R$-semimodule $M$, there exist $n\in\mathbb N$ and a surjective $R$-linear map $R^n\to M$. The additive structure need only be a commutative monoid, and $n=0$ is allowed.

## Native scope

The exact pinned declaration is `Module.Finite.exists_fin'`. Its full signature is:

```lean
Module.Finite.exists_fin'.{u_1, u_2} (R : Type u_1) (M : Type u_2) [Semiring R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] : ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective ⇑f
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.Finite.exists_fin'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cardinality.lean#L57), complete declaration and implementation.
