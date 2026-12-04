# Linear equivalences preserve finite presentation

Let $R$ be any ring and let $e:M\simeq_RN$ be a linear equivalence of left $R$-modules. If $M$ is finitely presented, then $N$ is finitely presented.

## Native scope

The exact pinned declaration is `Module.FinitePresentation.of_equiv`. Its full signature is:

```lean
Module.FinitePresentation.of_equiv.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} {N : Type u_3} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) [Module.FinitePresentation R M] :
  Module.FinitePresentation R N
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.FinitePresentation.of_equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L279), complete declaration and implementation.
