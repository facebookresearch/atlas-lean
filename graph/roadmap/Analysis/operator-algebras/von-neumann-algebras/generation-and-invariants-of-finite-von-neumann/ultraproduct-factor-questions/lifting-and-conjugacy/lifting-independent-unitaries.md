# Lifting independent unitaries

Suppose $u,v\in N^\mathcal{U}$ independent unitaries, then can they be lifted to sequences of pairwise independent unitaries in $N$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

Use [independence of unitaries](../independence-of-unitaries.md) and the common-index reading of [coordinatewise independent lifts](../coordinatewise-independent-lifts.md).

**Editorial setting.** Read the ambient algebras as II$_1$ factors in this topic. The individual source question leaves that type implicit; no result is asserted here for all tracial von Neumann algebras.

No separability or finiteness hypotheses beyond those in the question are assumed.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Independence of unitaries](../independence-of-unitaries.md)
- [Unitary lifts in a tracial ultraproduct](../unitary-lifts.md)
- [Coordinatewise independent lifts](../coordinatewise-independent-lifts.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.
- [Finite-spectrum lifts of independent unitaries](finite-spectrum-lifts-of-independent-unitaries.md)

## Expansion


Ma, Wu, and Ye answer Problem 30 affirmatively in Corollary 3.5, p. 13 of [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1): the [independent lifts can be chosen to have finite spectrum](finite-spectrum-lifts-of-independent-unitaries.md). The proof passes through orthogonal lifting for separable amenable subalgebras and, before that, for finite-dimensional subalgebras. The remaining proof prerequisites are the lift of a single finite-dimensional subalgebra, the free symmetry, and the Gram-operator estimates and correction argument used in Proposition 3.4 (Lemmas 2.1, 2.3, and 3.1–3.3).

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 30 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- M. Ma, W. Wu and Y. Ye, [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1), preprint.

Discovery cross-reference: `AMR-153-0030` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
