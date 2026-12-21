# Conditional-support affine hulls are vector subspaces under no-arbitrage

In the setting of the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md), for $1 \le t \le T$ let $D_t(\omega)$ be the smallest affine subspace of $\mathbb R^d$ containing the support of the [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) $\mu_t(\omega,\cdot)$ of $\Delta S_t$ given $\mathcal F_{t-1}$: the intersection of all sets $x+V$, with $x\in\mathbb R^d$ and $V$ a vector subspace of $\mathbb R^d$, such that $\mu_t(\omega,x+V)=1$. Under [(NA)](discrete-time-utility-maximization-problem.md), $D_t(\omega)$ is a [vector subspace](../../../../../Algebra/modules/submodule.md) of $\mathbb R^d$ almost surely.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Dalang–Morton–Willinger theorem](../../../../../Probability/martingales/fundamental-theorem-of-asset-pricing/dalang-morton-willinger-theorem.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)
- [Finite-dimensional subspaces are complete](../../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Completeness forces closedness](../../../../../Topology/uniform-spaces/complete-subsets-of-separated-uniform-spaces-are/completeness-forces-closedness.md)
- [A closed conull set contains the support](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/closed-conull-sets-contain-the-support.md)
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [The conditional distribution kernel is a regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md)
- [Conditional kernels agree off a marginal null set](../../../../../Probability/kernels/almost-everywhere-uniqueness-of-conditional-kern/conditional-kernels-agree-off-a-marginal-null-se.md)
- [Conditional expectation of a function of a pair as a conditional-distribution integral](../../../../../Probability/kernels/conditional-expectation-as-a-kernel-integral/conditional-expectation-of-a-function-of-a-pair.md)
- [Integrability against the conditional distribution](../../../../../Probability/kernels/conditional-expectation-as-a-kernel-integral/integrability-against-the-conditional-distribution.md)
- [The integral of a function with values in a closed convex set lies in the set](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/integrals-stay-in-closed-convex-sets.md)

## Expansion

This page becomes ready once:

- the [Dalang–Morton–Willinger theorem](../../../../../Probability/martingales/fundamental-theorem-of-asset-pricing/dalang-morton-willinger-theorem.md) and the [measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md) are ready (proof prerequisites)
- the statement is checked against a read settled source

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 3, Proposition 3.2 and its proof.
- J. Jacod and A. N. Shiryaev, "Local martingales and the fundamental asset pricing theorems in the discrete-time case", *Finance and Stochastics* 2:259–273, 1998, Theorem 3 (not read; unverified).
