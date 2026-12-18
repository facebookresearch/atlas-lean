# Asymmetric REINFORCE

Asymmetric REINFORCE is REINFORCE with a baseline applied to samples from a behavior policy, with no importance-sampling correction, so that the baseline weighs positive and negative rewards differently: the expected direction and objective, the operator that returns its limit policy for a baseline below the behavior policy's expected reward, the convergence of the expected algorithm on softmax logits to that limit policy for small learning rates, and the policy improvement obtained by iterating that operator.

- [Expected objective of asymmetric REINFORCE](objective.md)
- [Positive differentiable family of policies](positive-policy-family.md)
- [Expected asymmetric REINFORCE](expected-asymmetric-reinforce.md)
- [Limit-policy operator of asymmetric REINFORCE](asymmetric-reinforce-limit-operator.md)
- [Expected asymmetric REINFORCE on softmax logits converges to the limit policy](expected-asymmetric-reinforce-converges-to-the-limit-policy.md)
- [Policy improvement by the limit policies of asymmetric REINFORCE](policy-improvement-by-asymmetric-reinforce.md)
