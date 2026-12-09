# Topological groups

## Mathematical overview

Start with the [topological group](topological-group.md), noting that no separation axiom is built into the definition used here. Translations are homeomorphisms, so neighbourhoods of the identity determine the topology. They also give a practical test: a group homomorphism is [continuous if it is continuous at the identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Neighborhood.lean#L118 "continuous_of_continuousAt_one").

### Subgroups, quotients and actions

A subgroup inherits the subspace topology, and its closure is again a subgroup. An open subgroup is also closed: its complement is a union of open cosets. The [projection to the coset space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Quotient.lean#L53 "QuotientGroup.isOpenQuotientMap_mk") is open, whether or not the subgroup is normal. Normality lets the coset space inherit group operations; closedness is what makes that quotient group Hausdorff, and openness is what makes the coset topology discrete. These conditions answer different questions.

Use [actions on discrete spaces](continuous-monoid-and-group-actions/continuous-smul-discrete-iff-is-open-sta.md) to see why open subgroups arise: continuity is tested by the stabilizers. Compare this with [proper actions](proper-and-properly-discontinuous-group-actions/README.md), where compactness controls the action. The [space of closed subgroups](spaces-of-closed-subgroups/chabauty-topology.md) is another construction altogether: its points are subgroups, not cosets.

### Metrizability and uniform completion

Read [Birkhoff–Kakutani](birkhoff-kakutani-metrization.md) after working with the identity neighbourhoods. A countable neighbourhood basis at the identity gives first countability everywhere; with Hausdorffness, the theorem gives a compatible metric. Metrizability alone does not say which Cauchy filters converge.

For completion, use [uniform structures](../general-topology/uniform-spaces/README.md). The left and right uniformities of a topological group need not agree, though both induce its topology. For the two-sided uniformity, closeness requires both $x^{-1}y$ and $yx^{-1}$ to be near the identity; [Raikov completeness](completion-of-topological-groups/is-raikov-complete.md) uses this notion of Cauchy. For abelian groups the left and right uniformities agree; Mathlib's [canonical map into the additive uniform completion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/GroupCompletion.lean#L167 "UniformSpace.Completion.toCompl") is a group homomorphism.

### Profinite groups and finite quotients

A [profinite group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Basic.lean#L42 "ProfiniteGrp") is compact, Hausdorff and totally disconnected. In such a group, the open normal subgroups form a neighbourhood basis at the identity, and the group is [recovered as the inverse limit of its finite discrete quotients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Category/ProfiniteGrp/Limits.lean#L143 "ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor").

For a general topological group, [open profinite completion](profinite-completion-of-topological-groups/completion.md) uses only the quotients by open normal subgroups of finite index. It need not remember the original topology: for a connected group every such quotient is trivial. This is not completion for the group's two-sided uniformity. The [profinite completion of an abstract group](../../GroupTheory/profinite-and-topological-groups/profinite-rigidity/profinite-completion.md) instead uses all finite-index normal subgroups, equivalently applying the open construction with the discrete topology. See [profinite groups and residual finiteness](../../GroupTheory/profinite-and-topological-groups/profinite-groups-and-residual-finiteness/README.md) for what the abstract completion detects.

### Examples across mathematics

A [Lie group](../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/README.md) gives a topological group by forgetting the differentiable structure. The circle group is a compact connected example, not a profinite group. For a concrete use of the topology of matrix groups, read [discrete subgroups near the identity](discrete-subgroups-of-topological-groups/README.md#zassenhaus-neighborhood); smooth structure and Lie algebras are treated in the Lie groups guide.

For a possibly infinite Galois extension, the Krull topology records restriction to finite Galois subextensions. The resulting group is profinite. See [closures of subgroups in the Krull topology](../../FieldTheory/galois-theory/topological-closure-eq-fixing-subgroup-f.md) for how the topology enters the Galois correspondence.

Local compactness covers both classical finite-dimensional Lie groups and profinite groups, without requiring either structure. For locally compact Hausdorff groups, continue to [Haar measure](../../MeasureTheory/haar-measure/README.md) for invariant integration, and in the abelian case to [continuous-character Fourier integrals](../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/README.md) for integration against characters.

## Sources

Nicolas Bourbaki, *General Topology*, Chapters II–III, for uniform structures, identity neighbourhoods, coset spaces, and group completion. See the [metrization article](birkhoff-kakutani-metrization.md) for the original Birkhoff and Kakutani references.

Luis Ribes and Pavel Zalesskii, [*Profinite Groups*](https://link.springer.com/book/10.1007/978-3-642-01642-4), 2nd ed., Springer, 2010, Chapter 2, for profinite groups, finite quotients, and completion.

John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 7, for Lie groups; Gerald B. Folland, [*A Course in Abstract Harmonic Analysis*](https://www.routledge.com/A-Course-in-Abstract-Harmonic-Analysis/Folland/p/book/9781498727136), 2nd ed., CRC Press, 2016, Chapters 2 and 4, for Haar measure and locally compact abelian groups.

## Contents

- [Topological group](topological-group.md)
- [Subgroups and their topological closures](subgroups-and-their-topological-closures/README.md)
- [Open subgroups of topological groups](open-subgroups-of-topological-groups/README.md)
- [Birkhoff–Kakutani metrization theorem](birkhoff-kakutani-metrization.md)
- [Completion of topological groups](completion-of-topological-groups/README.md)
- [Profinite completion of topological groups](profinite-completion-of-topological-groups/README.md)
- [Continuous monoid and group actions](continuous-monoid-and-group-actions/README.md)
- [Proper and properly discontinuous group actions](proper-and-properly-discontinuous-group-actions/README.md)
- [Discrete subgroups of topological groups](discrete-subgroups-of-topological-groups/README.md)
- [Spaces of closed subgroups](spaces-of-closed-subgroups/README.md)
- [Continuous general linear groups and kernel commutators](continuous-general-linear-groups-and-kernel-comm/README.md)
- [Continuous homomorphisms from compact groups to the reals](continuous-homomorphisms-from-compact-groups-to/README.md)
- [Locally constant compactly supported functions have uniform stabilizers](exists-is-open-one-mem-forall-mul-eq-of.md)
