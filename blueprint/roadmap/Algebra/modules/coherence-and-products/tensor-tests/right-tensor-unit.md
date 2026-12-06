# The right tensor unit equivalence

For a commutative semiring $R$ and any $R$-semimodule $M$, the canonical linear equivalence $M\otimes_RR\simeq_RM$ sends $m\otimes r$ to $rm$ and has inverse $m\mapsto m\otimes1$.

## Native scope

The exact pinned declaration is `TensorProduct.rid`. Its full signature is:

```lean
TensorProduct.rid.{u_1, u_4} (R : Type u_1) [CommSemiring R] (M : Type u_4) [AddCommMonoid M] [Module R M] :
  TensorProduct R M R ≃ₗ[R] M
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [TensorProduct.rid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L71), complete declaration and implementation.
