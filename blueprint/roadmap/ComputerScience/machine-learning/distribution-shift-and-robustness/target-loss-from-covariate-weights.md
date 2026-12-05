# Target prediction loss from source covariate weights

Changing how often a feature occurs is different from changing what its label means. Only the former can be corrected by weighting feature frequencies alone.

**Theorem.** Let $P,Q$ be source and target laws on a finite feature set times $\{0,1\}$. Write $p_x=P(X=x)$ and $q_x=Q(X=x)$. Fix a common predictor $f$ and a bounded real loss $L(f(x),y)$. Suppose $q_x>0$ implies $p_x>0$ and, for every such $x$, the conditional label distributions agree. Put $w(x)=q_x/p_x$ if $p_x>0$, and zero otherwise. Then

$$
\mathbb E_Q[L(f(X),Y)]=\mathbb E_P[w(X)L(f(X),Y)].
$$

## Proof

Let $m(x)$ be the source conditional mean loss on source-positive cells, and zero elsewhere. Split the target sum by feature: on its support the target conditional mean is $m(x)$, so target risk is $\sum_x q_x m(x)$. Apply change of measure to the feature marginals: since $q_x=p_xw(x)$, this is $\sum_x p_xw(x)m(x)$. Expanding $m(x)$ gives the weighted source risk. Source-only cells contribute zero. The identity uses population weights, not estimated ones; it does not promise a precise finite-sample estimate when a target-common cell is rare in the source.

## Two failure tests

Let the forecast be identically zero and use squared error. If the source sees only $x=a$, a target-only $x=b$ can have all labels zero or all one with identical source evidence. If both populations put all mass at $a$ but the label changes from always zero to always one, every weight is one and target risk changes from zero to one. Support alone is not enough.

## Depends on

None.

## Proof depends on

- [Total expectation over a finite-valued variable](../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md) (split by feature).
- [Change of measure for importance weights](../bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-weight-mul.md) (the weight identity here is its finite-sum form).

## Sources

- Sugiyama, Krauledat and Müller, [“Covariate Shift Adaptation by Importance Weighted Cross Validation”](https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf), JMLR (2007), §2.1, eqs. (1)–(3), and §3, proof of Lemma 1. This is the fixed-predictor, finite-alphabet change of measure in that argument, not its cross-validation theorem.
- H. Pishro-Nik, [§5.1.5, Conditional Expectation](https://www.probabilitycourse.com/chapter5/5_1_5_conditional_expectation.php), law of iterated expectations for the split by feature.
