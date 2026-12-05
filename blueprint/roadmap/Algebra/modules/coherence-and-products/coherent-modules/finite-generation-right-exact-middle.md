# Finite generation passes through a right-exact pair

Let $R$ be any ring and $M\xrightarrow{f}N\xrightarrow{g}P\to0$ a right-exact pair of left $R$-modules: $\operatorname{im}f=\ker g$ and $g$ is surjective. If $M$ and $P$ are finitely generated, then $N$ is finitely generated. Injectivity of $f$ is not required.

## Native scope

The exact pinned declaration is `Module.Finite.of_exact`. Its full signature is:

```lean
Module.Finite.of_exact.{u_1, u_2, u_3, u_4} {R : Type u_1} {M : Type u_2} {N : Type u_3} {P : Type u_4} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
  {g : N →ₗ[R] P} (h_exact : Function.Exact ⇑f ⇑g) (h_surj : Function.Surjective ⇑g) [Module.Finite R M]
  [Module.Finite R P] : Module.Finite R N
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.Finite.of_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Finsupp.lean#L154), complete declaration and implementation.
