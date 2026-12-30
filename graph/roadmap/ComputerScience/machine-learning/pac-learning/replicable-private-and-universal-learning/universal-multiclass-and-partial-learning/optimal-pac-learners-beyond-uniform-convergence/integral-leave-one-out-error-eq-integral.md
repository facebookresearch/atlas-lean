# Expected leave-one-out error

For any learner (permutation invariance is not needed) and i.i.d.
labelled observations with law `D`, the expected leave-one-out error on `n + 1` observations
is the expected population risk of the learner trained on `n` observations.

Assume the fitted zero-one loss is jointly measurable in the training sample and test
observation.

## Sources

- I. Aden-Ali, Y. Cherapanamjeri, A. Shetty and N. Zhivotovskiy, *Optimal PAC Bounds without Uniform Convergence*, FOCS (2023), arXiv:2304.09167, Section 2.2, Assumptions 2.1 and 2.3. Remark 2.2, Eq. (1), gives the related upper bound `M_{n+1}/(n+1)` on the expected risk, not this equality.

The source assumes a permutation-invariant learner; the equality for any learner (using i.i.d. symmetry of the sample) is derived here.
