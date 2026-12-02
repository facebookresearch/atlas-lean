# Profinite groups and residual finiteness

Residually finite groups and residual finiteness of SL(2, Z). Profinite groups, the universal property of the profinite completion, the density of a group in its completion, and the characterization of residual finiteness by injectivity into the completion are linked in Mathlib below.

- [Residually finite group](residually-finite-group.md)
- [The modular group SL(2, Z) is residually finite](sl2z-is-residually-finite.md)

## Related topics

- [Profinite completion](../profinite-rigidity/profinite-completion.md): the profinite completion of a group.
- [Free groups are residually finite](../../free-groups/residual-properties-of-free-groups/free-groups-residually-finite.md): free groups are residually finite.
- [Malcev's theorem: finitely generated residually finite groups are Hopfian](../../presentations-and-decision-problems/finite-generation-and-presentation/residually-finite-groups-hopfian.md): finitely generated residually finite groups are Hopfian.

## In Mathlib

- [profinite groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Basic.lean#L42 "ProfiniteGrp")
- [the universal property of the profinite completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Completion.lean#L205 "ProfiniteGrp.ProfiniteCompletion.homEquiv")
- [a group has dense image in its profinite completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Completion.lean#L104 "ProfiniteGrp.ProfiniteCompletion.denseRange")
- [a group is residually finite exactly when it embeds in its profinite completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Completion.lean#L98 "ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite")
