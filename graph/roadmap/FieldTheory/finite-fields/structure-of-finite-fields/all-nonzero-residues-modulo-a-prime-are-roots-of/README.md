# All nonzero residues modulo a prime are roots of unity

For a prime natural number $p$, the subgroup of units $u\in(\mathbb Z/p\mathbb Z)^\times$ satisfying $u^{p-1}=1$ is the whole unit group. This includes $p=2$. This is Fermat's little theorem for the units modulo $p$.

## Idea

There are $p-1$ units in $(\mathbb Z/p\mathbb Z)^\times$. By Lagrange's theorem the order of each unit $u$ divides $p-1$, so $u^{p-1}=1$.

## Statements

- [Roots of unity of order dividing the prime minus one](roots-of-unity-of-order-dividing-the-prime-minus.md) — `ZMod.rootsOfUnity_eq_top`.

## In Mathlib

- [Field operations on residues modulo a prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/ZMod.lean#L30 "ZMod.instField")
