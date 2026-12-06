# Preference and group-relative policy optimization

Learning policies from pairwise preferences and from groups of sampled responses: KL-regularized reward maximization and its closed-form optimum, Bradley–Terry reward models, direct and identity preference optimization, trust-region and clipped surrogate objectives, group relative policy optimization with its published improvement bound and gradient biases, and asymmetric REINFORCE, which learns off-policy with a baseline and no importance sampling.

- [KL-regularized preference learning](kl-regularized-preference-learning/README.md)
- [Trust-region and clipped surrogates](trust-region-and-clipped-surrogates/README.md)
- [Group relative policy optimization](group-relative-policy-optimization/README.md)
- [Asymmetric REINFORCE](asymmetric-reinforce/README.md)
- [Bradley–Terry preferences as a logistic function of the reward difference](bradley-terry-eq-sigmoid.md)
- [Bradley–Terry preferences lie in the open interval (0, 1)](mem-ioo.md)
- [Bradley–Terry preferences of the two orders sum to one](add-swap.md)
- [The Plackett–Luce model for two responses is the Bradley–Terry model](plackett-luce-two.md)
- [Plackett–Luce weights sum to one over all rankings](sum-plackett-luce.md)
- [Group estimate as the population advantage of the empirical distribution](group-advantage-eq-population-advantage.md)
- [Group-relative advantage estimates sum to zero](sum-group-advantage.md)
- [Unregularized group estimate as the standardized reward](group-advantage-zero-eq-standardize.md)
- [Group estimate with the divisor G - 1 as a rescaled estimate](sub-div-sqrt-sample-var-unbiased-add-eq.md)
- [Sample z-score as a rescaled unregularized group estimate](sample-zscore-eq-mul-group-advantage-zer.md)
- [The KL-regularized reward objective is less than infinity](objective-lt-top.md)
- [Absolute continuity criterion for the KL-regularized reward objective](bot-lt-objective-iff.md)
- [The KL-regularized reward objective of an absolutely continuous policy](objective-eq-coe-sum.md)
- [Piecewise form of the terms of the PPO clipped surrogate](clip-term-eq-ite.md)
- [Clipped surrogate objective of proximal policy optimization](clipped-surrogate.md)
- [PPO clipped terms are locally constant beyond the clipping range on the advantage's side](eventually-clip-term-ratio-eq-and-has-fd.md)
- [Sampled PPO actions have positive old-policy mass or density almost surely](ae-forall-pos-of-map-eq-comp-prod.md)

## Related topics

- [Performance difference lemma](../performance-difference-lemma/README.md)
- [Natural policy gradient](../natural-policy-gradient/README.md)
- [Policy gradient theorem](../policy-gradient-theorem.md)
