# Bounded additive group homomorphisms

Between seminormed additive commutative groups $V,W$, a bounded additive group homomorphism is a function $f:V→W$ satisfying $f(u+v)=f(u)+f(v)$ and $‖f(v)‖≤C‖v‖$ for all $u,v\in V$, with a single real constant $C$ independent of the input.

## Idea

Additivity converts control at zero into control over differences everywhere. No scalar multiplication on either group is needed.

## Statements

- [An additive map with a uniform linear bound](an-additive-map-with-a-uniform-linear-bound.md) (`NormedAddGroupHom`)

## In Mathlib

- [Lifting a controlled surjectivity bound to a closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/ControlledClosure.lean#L35 "controlled_closure_of_complete") (`Analysis/Normed/Group/ControlledClosure`)
- [The induced homomorphism on completions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/HomCompletion.lean#L64 "NormedAddGroupHom.completion") (`Analysis/Normed/Group/HomCompletion`)
