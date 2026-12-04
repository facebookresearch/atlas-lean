# Degrees of finite purely inseparable extensions

For a finite purely inseparable extension E/F with characteristic exponent q, its degree is q^n for some n≥0. In characteristic zero q=1, so the degree is one.

## Proof sketch

Induct on the finite degree. An element outside the base gives a simple extension whose minimal polynomial is X^(q^m)−a, hence has q-power degree. The remaining tower degree is strictly smaller; multiply the two characteristic powers. If there is no such element, the extension has degree one.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean), IsPurelyInseparable.finrank_eq_pow320–342.
