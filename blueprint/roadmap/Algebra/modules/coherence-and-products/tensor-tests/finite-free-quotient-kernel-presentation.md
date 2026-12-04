# A finite free quotient with finite kernel is finitely presented

Let $R$ be any ring, $F$ a finitely generated free left $R$-module and $q:F\to M$ a surjective $R$-linear map. If $\ker q$ is finitely generated, then $M$ satisfies the finite-generator kernel-presentation predicate. In the ring context this is ordinary finite presentation. No projectivity assumption on $M$ is imposed.

## Native scope

The exact pinned declaration is `Module.finitePresentation_of_free_of_surjective`. Its full signature is:

```lean
Module.finitePresentation_of_free_of_surjective.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} {N : Type u_3} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M] (l : M →ₗ[R] N)
  (hl : Function.Surjective ⇑l) (hl' : l.ker.FG) : Module.FinitePresentation R N
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.finitePresentation_of_free_of_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L130), complete declaration and implementation.
