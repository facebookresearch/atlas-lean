# The regular semimodule is flat

For every commutative semiring $R$, its regular semimodule $R$ is flat over itself. The zero semiring is included.

## Native scope

The exact pinned declaration is `Module.Flat.self`. Its full signature is:

```lean
Module.Flat.self.{u} {R : Type u} [CommSemiring R] : Module.Flat R R
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [Module.Flat.self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Basic.lean#L166), complete declaration and implementation.
