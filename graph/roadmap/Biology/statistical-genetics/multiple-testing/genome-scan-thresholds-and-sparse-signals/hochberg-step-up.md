# Hochberg's step-up procedure

Rejecting the hypotheses with the smallest p-values up to the largest index whose p-value is at most alpha over its reverse rank controls the familywise error rate whenever the Simes inequality holds for every set of true nulls.

Let $p_{(1)}\le\dots\le p_{(m)}$ be ordered p-values of hypotheses $H_{(1)},\dots,H_{(m)}$, $\alpha\in(0,1)$, and assume the Simes inequality holds for every subset of true null p-values (for example under independence or MTP2 dependence).

**Theorem (Hochberg, 1988).** Under the hypotheses above, rejecting $H_{(1)},\dots,H_{(\hat k)}$ with

$$
\hat k=\max\Bigl(\{0\}\cup\Bigl\{k:\ p_{(k)}\le\frac{\alpha}{m-k+1}\Bigr\}\Bigr)
$$

(no rejection when $\hat k=0$) controls the familywise error rate at $\alpha$, and every hypothesis rejected by Holm's step-down procedure is also rejected.

## Depends on

None.

## Proof depends on

- [Simes' inequality and global test](simes-inequality.md)
- [The closed testing principle](../../../../Probability/hypothesis-testing/closed-testing-principle/measure-closed-familywise-error-le.md)
- [Holm's procedure controls the FWER](../../../../Probability/hypothesis-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Step-up rule with Holm critical values.
2. Closure argument using the Simes test.
3. FWER control and dominance over Holm.

## Sources

- [Y. Hochberg, *A sharper Bonferroni procedure for multiple tests of significance*, Biometrika 75 (1988), 800-802](https://doi.org/10.1093/biomet/75.4.800)
