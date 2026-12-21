# Oracle-efficient contextual bandits

Contextual bandits with policy classes and regression oracles: Exp4 for expert advice, epoch-greedy, the optimal oracle-efficient ILOVETOCONBANDITS algorithm, and FALCON with offline regression oracles.

[The Exp4 algorithm](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md) combines the experts' advice and mixes it with uniform exploration. [Expected regret of Exp4 against the best expert](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4-regret-against-the-best-expert.md) gives the bound for a fixed mixing parameter.

- [Epoch-greedy contextual bandits](epoch-greedy-contextual-bandits.md)
- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [The epoch-greedy algorithm](epoch-greedy-algorithm.md)
- [Exploitation cost of an epoch](epoch-greedy-exploitation-cost.md)
- [Epoch-greedy regret with sample-dependent exploitation counts](epoch-greedy-regret-by-epochs.md)
- [Epoch-greedy regret with deterministic exploitation counts](epoch-greedy-deterministic-counts.md)
- [Second moment of an importance-weighted arm reward](importance-weighted-arm-second-moment.md)
- [Exp4 estimates each expert's reward without bias](exp4-unbiased-expert-estimate.md)
- [Log-weight bounds for Exp4](exp4-log-weight-bounds.md)
- [Weighted square bound for Exp4 expert estimates](exp4-weighted-square-bound.md)
- [Second moment of an Exp4 arm estimate](exp4-arm-second-moment.md)
- [Expected regret of Exp4 tuned to a reward bound](exp4-tuned-regret.md)
- [Optimal contextual bandits from offline regression oracles](falcon-offline-regression-oracle-contextual-bandits.md)
- [Fixed-kernel offline regression guarantee](fixed-kernel-offline-regression-guarantee.md)
- [Uniform exploration reward estimator](epoch-greedy-uniform-reward-estimator.md) — unbiased policy scores and their second moment under uniform arm selection.
- [Finite-class empirical reward maximization](epoch-greedy-finite-class-erm.md) — uniform Bernstein control and the expected reward gap after exploration.
- [Epoch-greedy regret decomposition](epoch-greedy-regret-decomposition.md) — a horizon bound for sample-dependent exploitation lengths.
- [Epoch count for square-root exploitation lengths](epoch-greedy-epoch-count.md) — converts rounded epoch lengths into a horizon bound.
- [Policy classes and the arg max oracle for i.i.d. contextual bandits](policy-class-and-arg-max-oracle.md)
- [The policy optimisation problem in ILOVETOCONBANDITS](smoothed-policy-optimization.md)
- [Coordinate descent for the bandit policy constraints](bandit-coordinate-descent.md)
- [Oracle calls per pass of bandit coordinate descent](arg-max-calls-per-pass.md)
- [Regret and oracle-call bounds for ILOVETOCONBANDITS](regret-and-oracle-call-bounds.md)

## Exp4 and expert advice

[Exp4](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4.md) puts weights on experts rather than on
arms. The learner samples one arm, then scores each expert by averaging the resulting
[reward estimates](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/importance-estimate.md)
according to that expert's advice. The estimates are
[unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
when the earlier rounds are held fixed.

As in [Exp3 with uniform mixing](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md),
the potential is the logarithm of the total weight. The
[quadratic upper bound for the exponential](../../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/quadratic-upper-bound-for-e-x-on-the-unit-interval.md)
controls its growth from above; the weight of a single expert gives the comparison from below. The
[fixed-parameter regret bound](../../multi-armed-bandits/oblivious-adversarial-bandit-model/exp4-regret-against-the-best-expert.md)
assumes that one expert always recommends the uniform distribution. For a bound $g$ on the best expert's total
expected reward, the tuning problem is to balance $(e-1)\gamma g$ against $K\ln(N)/\gamma$ subject to
$0<\gamma\le 1$, where $K$ counts arms and $N$ counts experts.
