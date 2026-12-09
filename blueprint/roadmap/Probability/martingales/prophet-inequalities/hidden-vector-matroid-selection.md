# Hidden-vector matroid selection against worst order, as a statement

This is the statement that, for each full-ground matroid on $[n]$, there is a probability law on finite bit-string seeds and a rule chosen before the fixed nonnegative weights $w=(w_e)$. The seed designates a set of observed labels $J$. The online core sees the seed and the vector $s_e=w_e$ for $e\in J$, $s_e=0$ otherwise, along with the labelled weight prefix through the current arrival. The actual accepted set is the core's accepted prefix with $J$ removed; the observed labels cannot earn reward. For every seed, nonnegative weight vector, arrival permutation and prefix this actual set is independent.

Writing $R(w,r,\pi)$ for the sum of finally accepted weights, the guarantee is

$$
\mathbb E_r\big[\min_{\pi\in S_n} R(w,r,\pi)\big]\;\ge\;2^{-293}\max_{I\text{ independent}}\sum_{e\in I}w_e
$$

for each fixed $w\ge0$. The minimum is inside the seed expectation.

Babaioff, Immorlica, Kempe and Kleinberg (2018), defining the matroid secretary problem, wrote: "We leave as an open question the existence of constant-competitive algorithms for general matroids." (J. ACM 65 (2018), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary" (OpenAI Math Release preprint OAI:One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026, September 23, 2026, Proposition 2.1). The source is a preprint; no published version is listed. Singla claims a resolution of the matroid secretary conjecture in an independent preprint, "The Matroid Secretary Conjecture is True" (arXiv:2609.14555, 2026); it too is a preprint with no published version listed.

**Conventions.** Use the finite matroid and the measurable, irrevocable prefix decision rule with an observed-label mask as defined above.

## Depends on

- [Irrevocable matroid prefix rules](online-matroid-prefix-rule.md)

## Expansion

Specify the sampling and the feasible core independently of the weight vector, then prove the weighted lower bound by decomposing the offline optimum into the strata used by the allocation rule. Keep the observed labels excluded and do not average the adversarial order as if it were uniform.

## Sources

- [Comparator statement: `OAI.MatroidProphet.Assigned.hidden_vector`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.lean#L137-L239), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/111.md)
- M. Babaioff, N. Immorlica, D. Kempe and R. Kleinberg, "Matroid secretary problems", *Journal of the ACM* 65 (2018), <https://doi.org/10.1145/3212512>, abstract.
- S. Singla, "The Matroid Secretary Conjecture is True", [arXiv:2609.14555](https://arxiv.org/abs/2609.14555) (2026), abstract. The source is a preprint; no published version is listed.
- OpenAI, "One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary", OpenAI Math Release preprint OAI:One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026, September 23, 2026, Proposition 2.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf>. The source is a preprint; no published version is listed.
