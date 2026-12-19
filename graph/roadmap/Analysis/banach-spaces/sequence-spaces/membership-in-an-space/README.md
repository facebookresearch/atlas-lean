# Membership in an ℓᵖ space

Let $I$ be any index set and $x=(x_i)_{i\in I}$ with $x_i$ in the normed additive commutative group $E_i$. For this family and $p∈[0,∞]$, the $ℓ^p$ membership condition has three cases. For $p=0$, only finitely many coordinates are nonzero. For $p=∞$, the norms $‖x_i‖$ are bounded above. For finite $p>0$, the family $i↦‖x_i‖^p$ is summable.

## Idea

For example, the constant real sequence $x_n=1$ is bounded, so it belongs to $ℓ^∞$. It is not finitely supported, and for every finite $p>0$ the sum of its $p$th powers diverges: each summand is one.

## Statements

- [The three exponent cases for a family of vectors](the-three-exponent-cases-for-a-family-of-vectors.md) (`Memℓp`)

## In Mathlib

- [Identification with the full product for a finite index type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/LpEquiv.lean#L56 "Equiv.lpPiLp") (`Analysis/Normed/Lp/LpEquiv`)
- [A uniformly bounded family of coordinate operators acts on ℓᵖ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpHolder.lean#L45 "lp.mapCLM") (`Analysis/Normed/Lp/lpHolder`)
