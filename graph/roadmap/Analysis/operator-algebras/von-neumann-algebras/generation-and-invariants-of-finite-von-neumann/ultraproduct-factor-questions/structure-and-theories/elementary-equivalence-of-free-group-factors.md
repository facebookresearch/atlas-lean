# Elementary equivalence of free group factors

Are the factors $L(\mathbb{F}_n)$ elementarily equivalent for different values of $n$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

The source does not specify the rank range. The nonabelian finite-rank reading has $n=2,3,\ldots$; including abelian ranks is not intended without a separate reading of the question.

The [normal tracial isomorphism question for interpolated free group factors](../../isomorphism-of-interpolated-free-group-factors.md) is stronger and also covers the infinite-rank factor and noninteger parameters. Normal trace-preserving isomorphisms would imply a positive answer to the elementary-equivalence question. The converse is not asserted, and failure of the isomorphism target would not settle this weaker question. The reduced $C^*$-algebra version is a different question.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof depends on

No resolution of the question is assumed. The comparison of the finite ranks is made precise by:

- [Elementary equivalence along the amplifications of a factor](elementary-equivalence-along-the-amplifications-of-a-factor.md)
- [The amplifications that are elementarily equivalent to a factor form a closed subgroup](../amplifications-elementarily-equivalent-to-a-factor.md)

## Expansion

For the reading $n = 2, 3, \dots$ the linked page compares the factors $M_n = L(\mathbb F_2)^{1/\sqrt{n-1}}$. Three steps remain.

- Identify $L(\mathbb F_n)$ with $M_n$ for the integers $n \ge 3$ (K. Dykema; F. Rădulescu). Then all $L(\mathbb F_n)$ with $n \ge 2$ are elementarily equivalent if and only if $L(\mathbb F_2)$, $L(\mathbb F_3)$ and $L(\mathbb F_4)$ are, and if and only if the closed subgroup $\mathcal E(L(\mathbb F_2))$ is $\mathbb R_{>0}$.
- Decide which closed subgroup $\mathcal E(L(\mathbb F_2))$ is. This is the question itself. A positive answer to the stronger isomorphism question above would imply that it is all of $\mathbb R_{>0}$; a negative answer to that question would not decide it.
- State the comparison with the factor $L(\mathbb F_\infty)$ of infinite rank separately; the linked page does not cover it.

Keep elementary equivalence distinct from the stronger normal trace-preserving isomorphism question and from elementary equivalence in the $C^*$-algebra language.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 36 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- Farah, Hart and Sherman, [Model theory of operator algebras III: elementary equivalence and II$_1$ factors](https://doi.org/10.1112/blms/bdu012), Bulletin of the London Mathematical Society 46 (2014), 609–628. Version read: [arXiv:1111.0998v1](https://arxiv.org/abs/1111.0998v1), Sections 2.2–2.3 for the tracial language and theories.

- OpenAI, [An isomorphism of the free group factors, September 23, 2026](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-isomorphism-of-the-free-group-factors-September-23-2026/An-isomorphism-of-the-free-group-factors-September-23-2026.pdf), preprint.
- D. Shlyakhtenko, [On the Isomorphism of Semicircular Algebras](https://arxiv.org/abs/2610.19590v1), preprint.

Discovery cross-reference: `AMR-153-0036` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
- One of the sources given here is OpenAI's published material, which we have not read, so we have not checked the statement against it.
