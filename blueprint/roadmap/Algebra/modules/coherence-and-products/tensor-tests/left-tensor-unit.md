# The left tensor unit equivalence

For a commutative semiring $R$ and any $R$-semimodule $M$, the canonical linear equivalence $R\otimes_RM\simeq_RM$ sends $r\otimes m$ to $rm$ and has inverse $m\mapsto1\otimes m$.

## Native scope

The exact pinned declaration is `TensorProduct.lid`. Its full signature is:

```lean
TensorProduct.lid.{u_1, u_4} (R : Type u_1) [CommSemiring R] (M : Type u_4) [AddCommMonoid M] [Module R M] :
  TensorProduct R R M ≃ₗ[R] M
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [TensorProduct.lid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L38), complete declaration and implementation.
