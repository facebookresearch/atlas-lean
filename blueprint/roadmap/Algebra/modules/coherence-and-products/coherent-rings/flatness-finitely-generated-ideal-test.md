# Finitely generated ideals test flatness

For a commutative ring $R$ and any $R$-module $M$, flatness of $M$ is equivalent to injectivity of $I\otimes_RM\to R\otimes_RM$ for every finitely generated ideal $I\subset R$. No Noetherian hypothesis is required.

## Native scope

The exact pinned declaration is `Module.Flat.iff_rTensor_injective`. Its full signature is:

```lean
Module.Flat.iff_rTensor_injective.{u, v} {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] :
  Module.Flat R M ↔ ∀ ⦃I : Ideal R⦄, I.FG → Function.Injective ⇑(LinearMap.rTensor M (Submodule.subtype I))
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.Flat.iff_rTensor_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Tensor.lean#L80), complete declaration and implementation.
