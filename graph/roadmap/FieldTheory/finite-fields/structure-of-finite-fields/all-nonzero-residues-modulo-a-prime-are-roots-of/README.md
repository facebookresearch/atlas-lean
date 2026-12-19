# All nonzero residues modulo a prime are roots of unity

For a prime natural number $p$, the subgroup of units $u\in(\mathbb Z/p\mathbb Z)^\times$ satisfying $u^{p-1}=1$ is the whole unit group. This includes $p=2$.

## Idea

For $p=2$ the exponent $p-1$ is one and the unit group has only the identity. The same subgroup equality includes this smallest prime.

## Statements

- [Roots of unity of order dividing the prime minus one](roots-of-unity-of-order-dividing-the-prime-minus.md) — `ZMod.rootsOfUnity_eq_top`.

## In Mathlib

- [Field operations on residues modulo a prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/ZMod.lean#L30 "ZMod.instField")
