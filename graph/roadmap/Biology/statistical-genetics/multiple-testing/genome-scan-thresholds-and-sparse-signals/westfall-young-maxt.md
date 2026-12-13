# Westfall-Young step-down maxT under subset pivotality

Under subset pivotality, the step-down maxT procedure with resampling quantiles of successive maxima strongly controls the familywise error rate for arbitrarily dependent statistics, such as SNPs in linkage disequilibrium.

Let test statistics $T_1,\dots,T_m$ test hypotheses $H_1,\dots,H_m$, let subset pivotality hold (for every subset $J$ of true nulls the joint law of $(T_j)_{j\in J}$ is the same under any configuration of the other hypotheses as under the complete null), and let quantiles be computed from the complete-null distribution, for example by permutation.

**Theorem (Westfall and Young, 1993).** Under the hypotheses above, ordering $|T_{r_1}|\ge\dots\ge|T_{r_m}|$, the adjusted p-values

$$
\tilde p_{r_j}=\max_{k\le j}\Pr\Bigl(\max_{l\ge k}|T^0_{r_l}|\ge|t_{r_k}|\Bigr)
$$

define a step-down procedure with $\Pr(\text{reject any true }H_j)\le\alpha$ for every configuration of true and false hypotheses.

## Depends on

None.

## Proof depends on

- [The closed testing principle](../../../../Probability/hypothesis-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [Permutation threshold for the maximum statistic of a genome scan](../permutation-thresholds-for-genome-scans/permutation-maximum-threshold.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Subset pivotality condition.
2. Step-down maxT adjusted p-values.
3. Strong FWER control via closure.

## Sources

- [Y. Ge, S. Dudoit and T. P. Speed, *Resampling-based multiple testing for microarray data analysis*, Test 12 (2003), 1-77](https://doi.org/10.1007/BF02595811)
- P. H. Westfall and S. S. Young, Resampling-Based Multiple Testing, Wiley (1993).
