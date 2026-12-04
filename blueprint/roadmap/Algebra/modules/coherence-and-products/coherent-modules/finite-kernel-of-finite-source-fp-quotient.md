# A finite source and finitely presented quotient give a finite kernel

Let $R$ be any ring and $q:M\to N$ a surjective homomorphism of left $R$-modules. If $M$ is finitely generated and $N$ is finitely presented, then $\ker q$ is finitely generated. The source need not be finitely presented or free.

## Native scope

The exact pinned declaration is `Module.FinitePresentation.fg_ker`. Its full signature is:

```lean
Module.FinitePresentation.fg_ker.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} {N : Type u_3} [Ring R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M] [h : Module.FinitePresentation R N] (l : M →ₗ[R] N)
  (hl : Function.Surjective ⇑l) : l.ker.FG
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.FinitePresentation.fg_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L192), complete declaration and implementation.
