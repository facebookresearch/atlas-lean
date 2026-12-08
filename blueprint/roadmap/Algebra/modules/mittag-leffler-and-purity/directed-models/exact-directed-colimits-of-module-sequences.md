# Exact directed colimits of module sequences

Let $0\to A_i\to B_i\to C_i\to 0$ be a directed system of short exact
sequences of ordinary modules over a commutative unital ring, with commuting
transition squares. Form the three direct-sum quotient colimits and the maps
induced by the stage maps. The resulting sequence
$0\to \operatorname{colim}_i A_i\to \operatorname{colim}_i B_i\to
\operatorname{colim}_i C_i\to 0$ is exact. No countability or finite-generation
hypothesis is required.

## Proof

Bundle the modules in a common carrier universe containing all three families
and both shape universes. The nonempty directed preorder gives a filtered
thin category. The universe bounds hold at this carrier height; the
small-shape colimit construction for additive commutative groups supplies
colimits of this shape. Thus the categorical exact filtered-colimit theorem
applies. The stage-preserving quotient comparison identifies the induced
maps as well as the three colimit objects, transporting short exactness.

## Sources

- [Stacks Project, Algebra, exact directed colimits](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L908-L981)
- [Mathlib, small-shape additive-group colimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Colimits.lean#L262-L281)

## Depends on

- [Directed systems of ordinary modules](directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](direct-sum-quotient-model-for-module-colimits.md)

## Proof depends on

- [Exact filtered module colimits](../../../not-yet-classified/exact-filtered-colimits/has-exact-filtered-colimits-of-shape.md)
