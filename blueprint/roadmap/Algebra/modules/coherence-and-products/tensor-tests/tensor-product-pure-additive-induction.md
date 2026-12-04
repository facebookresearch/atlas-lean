# Induction on pure tensors and addition

For a commutative semiring $R$ and $R$-semimodules $M,N$, a proposition $P(z)$ holds for every $z\in M\otimes_RN$ if it holds on every pure tensor and is closed under addition. No separate zero premise is needed, since $0=0\otimes0$.

## Native scope

The exact pinned declaration is `TensorProduct.inductionOn`. Its full signature is:

```lean
TensorProduct.inductionOn.{u_1, u_5, u_6} {R : Type u_1} [CommSemiring R] {M : Type u_5} {N : Type u_6}
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] {motive : TensorProduct R M N → Prop}
  (z : TensorProduct R M N) (tmul : ∀ (x : M) (y : N), motive (x ⊗ₜ[R] y))
  (add : ∀ (x y : TensorProduct R M N), motive x → motive y → motive (x + y)) : motive z
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [TensorProduct.inductionOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L136), complete declaration and implementation.
