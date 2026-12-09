# Convergence of the regular-tree advantage to its infimum

Fix an integer $b\ge 2$ and a channel parameter $-1/2\le\lambda\le 1$. Give every vertex exactly $b$ children. Let $a_n$ be the expected total variation of the root posterior from its uniform three-state prior, using the prior as the posterior at observations of zero mass. At depth zero the observation is the root spin; at the next depth it is the multiset of the children's observations, not their ordered list.

The sequence $(a_n)$ is nonincreasing and converges to its infimum:

$$
\lim_{n\to\infty} a_n=\inf_{n\ge 0}a_n\in[0,1].
$$

No supercriticality assumption is needed for this limit to exist.

## Depends on

- [Three-state broadcast law and multiset observations](three-state-multiset-observation.md)

## Proof depends on

- [Reconstruction advantage as an average of conditional-law distances](advantage-as-mean-conditional-distance.md)

## Proof outline

A single random transition, independent of the root given the current observation, grows the boundary by one level. Applying it to each conditional law and to their marginal cannot increase their total variation distances.

## Sources

- [OpenAI, the observation-growth kernel, `observedAdvantage_antitone` and `observedAdvantage_tendsto`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Observation.lean#L218-L267), specialized to [fixed offspring](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateSupercritical.lean#L68-L73).
- [Contraction of the advantage under a common observation kernel](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Basic.lean#L272-L281).
