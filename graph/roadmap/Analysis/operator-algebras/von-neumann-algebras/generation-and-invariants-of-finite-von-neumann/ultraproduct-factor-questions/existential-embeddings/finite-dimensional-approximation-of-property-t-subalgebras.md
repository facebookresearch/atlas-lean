# Finite-dimensional approximation of property-T subalgebras

Let $N$ be a II$_1$ factor with Haagerup's property, and $B\subset N^\mathcal{U}$, with Property (T). Then are there finite dimensional subalgebras $M_n\subset N$ such that $B\subset \prod_{n\to \mathcal{U}}M_n$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

Use [Existential embeddings and existential closure](../existential-embedding-conventions.md).

No separability or finiteness hypotheses beyond those in the question are assumed.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Existential embeddings and existential closure](../existential-embedding-conventions.md)
- [Matricial approximability in tracial ultraproducts](matricial-approximability-in-tracial-ultraproducts.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.

## Expansion


[Matricial approximability with respect to $N$](matricial-approximability-in-tracial-ultraproducts.md) gives a way to separate the two issues in the question. For a countably incomplete ultrafilter, the [matrix-subfactor criterion](matrix-subfactor-criterion-for-matricial-approximability.md) gives the requested containment for separable $B$ once matricial approximability is established. The [uniform finite-tuple theorem](uniform-approximation-by-finite-dimensional-subalgebras.md) is the step in Peterson's proof of Theorem 3.5, (4) implies (1), that turns coordinatewise completely positive factorizations into approximation by internal finite-dimensional subalgebras. What remains is to connect the Haagerup and Property (T) hypotheses to the requisite approximation and to address containment of the whole of $B$ in one ultraproduct when $B$ is not assumed separable.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 12 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- J. Peterson, [On ultraproduct approximations and property (T) factors](https://arxiv.org/abs/2605.16669v2), preprint.

Discovery cross-reference: `AMR-153-0012` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
