# Quotients by finitely generated kernels preserve finite presentation

Let $R$ be any ring and $q:M\to N$ a surjective homomorphism of left $R$-modules. If $M$ is finitely presented and $\ker q$ is finitely generated, then $N$ is finitely presented.

## Native scope

The exact pinned declaration is `Module.finitePresentation_of_surjective`. Its full signature is:

```lean
Module.finitePresentation_of_surjective.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} {N : Type u_3} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [h : Module.FinitePresentation R M] (l : M →ₗ[R] N)
  (hl : Function.Surjective ⇑l) (hl' : l.ker.FG) : Module.FinitePresentation R N
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.finitePresentation_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L174), complete declaration and implementation.
