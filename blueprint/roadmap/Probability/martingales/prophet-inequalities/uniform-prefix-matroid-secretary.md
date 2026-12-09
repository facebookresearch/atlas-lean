# Matroid secretary selection with a uniform observation prefix, as a statement

This is the statement that, for every matroid on all $n$ labels, there exist a finite seed law and a measurable rule chosen independently of the nonnegative fixed weights. The seed sets an observation length $K\in\{0,\ldots,n\}$. The rule rejects the first $K$ arrivals and thereafter uses only the seed and the labelled weight prefix including the current arrival. For every seed, nonnegative weight vector, permutation and time, the accepted set is independent.

On any probability space, let the seed and a uniform reference permutation $\sigma$ of all $n$ labels be independent and measurable with the prescribed laws. Any measurable actual permutation $\pi$ is allowed provided that its first $K$ labels agree in order with $\sigma$ almost surely. The actual reward is integrable, and its expectation is at least $2^{-293}$ times the offline maximum independent-set weight. No independence assumption is imposed on the suffix of $\pi$.

Babaioff, Immorlica, Kempe and Kleinberg (2018), defining the matroid secretary problem, wrote: "We leave as an open question the existence of constant-competitive algorithms for general matroids." (J. ACM 65 (2018), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary" (OpenAI Math Release preprint OAI:One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026, September 23, 2026, Corollary 7.1). The source is a preprint; no published version is listed. Singla claims a resolution of the matroid secretary conjecture in an independent preprint, "The Matroid Secretary Conjecture is True" (arXiv:2609.14555, 2026); it too is a preprint with no published version listed.

**Conventions.** Use a uniform permutation, an independent finite seed, and a measurable observation-length and online decision map with the prefix constraints above.

## Depends on

- [Irrevocable matroid prefix rules](online-matroid-prefix-rule.md)

## Proof depends on

- [Hidden-vector matroid selection against worst order, as a statement](hidden-vector-matroid-selection.md)

## Expansion

Verify the sampling bridge from the observed set and extra seed randomness to a uniform ordered prefix of seed-chosen length. Check both extreme prefix lengths and retain the adversarial conditioning on the suffix.

## Sources

- [Comparator statement: `OAI.MatroidProphet.Assigned.secretary`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.lean#L213-L242), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/111.md)
- M. Babaioff, N. Immorlica, D. Kempe and R. Kleinberg, "Matroid secretary problems", *Journal of the ACM* 65 (2018), <https://doi.org/10.1145/3212512>, abstract.
- S. Singla, "The Matroid Secretary Conjecture is True", [arXiv:2609.14555](https://arxiv.org/abs/2609.14555) (2026), abstract. The source is a preprint; no published version is listed.
- OpenAI, "One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary", OpenAI Math Release preprint OAI:One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026, September 23, 2026, Corollary 7.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf>. The source is a preprint; no published version is listed.
