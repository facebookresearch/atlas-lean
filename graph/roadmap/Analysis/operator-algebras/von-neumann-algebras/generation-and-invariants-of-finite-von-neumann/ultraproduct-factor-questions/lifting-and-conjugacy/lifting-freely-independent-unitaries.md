# Lifting freely independent unitaries

Suppose $u,v\in N^\mathcal{U}$ are freely independent unitaries, then can they be lifted to sequences of pairwise $k$-independent unitaries in $N$ for all $k$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Question as posed.** This records the survey's question without asserting a resolution or continued openness.

## Definitions and scope

Use [independence of unitaries](../independence-of-unitaries.md) and the quantifier conventions for [coordinatewise independent lifts](../coordinatewise-independent-lifts.md).

**Editorial setting.** Read the ambient algebras as II$_1$ factors in this topic. The individual source question leaves that type implicit; no result is asserted here for all tracial von Neumann algebras.

**Quantifier caveat.** The source does not say whether one pair of lifts must work for every $k$ or whether the lifts may depend on $k$, nor whether $k$-independence is required at every index or only on a $\mathcal U$-large set of indices. Requiring one pair of lifts that is $k$-independent for every $k$ at every index means, by the definition of free independence, that $W^*(u_n)$ and $W^*(v_n)$ are freely independent for every $n$. Settle these choices before selecting a formal statement.

No separability or finiteness hypotheses beyond those in the question are assumed.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Independence of unitaries](../independence-of-unitaries.md)
- [Unitary lifts in a tracial ultraproduct](../unitary-lifts.md)
- [Coordinatewise independent lifts](../coordinatewise-independent-lifts.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.
- [Simultaneous finite-order lifts of freely independent Haar unitaries](simultaneous-finite-order-lifts-of-haar-unitaries.md)

## Expansion


For freely independent Haar unitaries, [the ultrafilter-large form of Patchell and Shiner's Theorem A](simultaneous-finite-order-lifts-of-haar-unitaries.md) gives one pair of lifts such that, for each fixed $k$, the generated coordinate algebras are $k$-independent on a set in $\mathcal U$ (§2, pp. 8–9). The proof uses [finite-dimensional abelian lifts](finite-dimensional-abelian-lifts.md), whose proof in turn uses the [even alternating moment criterion](even-alternating-moment-criterion.md). The remaining work is to expand the finite-dimensional lifting construction invoked in the proof of Theorem C (§2, p. 8) and to distinguish the Haar, ultrafilter-large conclusion from readings of the survey question that omit the Haar hypothesis or require independence at every index.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 31 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- G. Patchell and A. Shiner, [Lifting for N-independent sets in II$_1$ factors](https://arxiv.org/abs/2609.10087v1), preprint.

Discovery cross-reference: `AMR-153-0031` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
