# Finite presentation of kernel and quotient gives the middle module

Let $R$ be any ring and $q:M\to N$ a surjective homomorphism of left $R$-modules. If $N$ and $\ker q$ are finitely presented, then $M$ is finitely presented. Finite generation of $M$ is a consequence, not an additional hypothesis.

## Native scope

The exact pinned declaration is `Module.finitePresentation_of_ker`. Its full signature is:

```lean
Module.finitePresentation_of_ker.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_3} {N : Type u_2} [Ring R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Module.FinitePresentation R N] (l : M →ₗ[R] N)
  (hl : Function.Surjective ⇑l) [Module.FinitePresentation R ↥l.ker] : Module.FinitePresentation R M
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.finitePresentation_of_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L220), complete declaration and implementation.
