# Learning auctions by regret minimization

Optimal multi-item auction design can be posed as learning: choose a parametrized auction that maximizes revenue on sampled valuations subject to zero empirical ex post regret. Revenue and regret on the sample generalize to the true distribution at a rate governed by covering numbers, which are bounded for the neural architectures used.

## Idea

Expected ex post regret is a quantitative relaxation of dominant-strategy incentive compatibility that can be estimated from samples and differentiated. Softmax-and-minimum layers make every output a feasible allocation, and a payment layer scaled by allocated value enforces individual rationality.

## Statements

- [Revenue and regret generalize from samples](revenue-and-regret-generalize-from-samples.md)
- [Auction design as regret-constrained learning](auction-design-as-regret-constrained-learning.md)
- [Softmax-minimum layers parametrize feasible allocations](softmax-minimum-layers-parametrize-feasible-allocations.md)
- [Covering number bounds for RegretNet](covering-number-bounds-for-regretnet.md)

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Sections 2–3.
