# Finite-dimensional linear isomorphisms are bounded

Between finite-dimensional K-normed spaces, every linear isomorphism is a Banach-space isomorphism. Hence nonzero spaces of the same finite dimension have finite d_BM.

## Proof sketch

Every finite-dimensional linear map is continuous; apply this to the map and its inverse. Bases give an algebraic isomorphism when dimensions agree.

## Depends on

- [Banach–Mazur distance](banach-mazur-distance.md)
- [Banach-space isomorphisms](banach-space-isomorphism.md)
- [Auerbach's theorem](../../auerbach-bases/exists-auerbach-basis.md)

## Sources

- The mathlib Community, [FiniteDimension.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L365-L377), `LinearEquiv.toContinuousLinearEquiv`.
- The mathlib Community, [FiniteDimension.lean at `fc4f59e5`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L412-L431), `ContinuousLinearEquiv.ofFinrankEq`.
- G. Pisier, [Grothendieck’s theorem, past and present](https://arxiv.org/abs/1101.4195v3), §2, definition of $d(B_1,B_2)$ preceding Corollary 2.7; apply the definition to the continuous linear isomorphism.
