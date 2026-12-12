# Individual-sample mutual-information generalization bound

Replacing whole-sample mutual information $I(S; W)$ by the average of per-example terms $\frac{1}{n} \sum_{i=1}^n \sqrt{2 \sigma^2 I(W; Z_i)}$ never loosens the Xu–Raginsky expected generalization bound.

Let $n \ge 1$, let $S = (Z_1, \dots, Z_n) \sim \mu^{\otimes n}$, and let $P_{W \mid S}$ be a randomized learning algorithm. Assume that for the independent copy $(\bar{W}, \bar{Z}) \sim P_W \otimes \mu$, $\ell(\bar{W}, \bar{Z})$ is $\sigma$-sub-Gaussian for some $\sigma > 0$. Mutual information is measured in nats.

Then the expected generalization error satisfies the **individual-sample mutual-information (ISMI)** bound

$$
\bigl|\operatorname{gen}(\mu, P_{W \mid S})\bigr| \le \frac{1}{n} \sum_{i=1}^{n} \sqrt{2 \sigma^2 \, I(W; Z_i)}.
$$

Furthermore, because $Z_1, \dots, Z_n$ are independent, the chain rule and conditioning-reduces-entropy yield $\sum_{i=1}^n I(W; Z_i) \le I(W; S)$; by concavity of the square root (Jensen's inequality),

$$
\frac{1}{n} \sum_{i=1}^{n} \sqrt{2 \sigma^2 \, I(W; Z_i)} \le \sqrt{\frac{2 \sigma^2}{n} \sum_{i=1}^{n} I(W; Z_i)} \le \sqrt{\frac{2 \sigma^2}{n} \, I(S; W)},
$$

so the ISMI bound is always at least as tight as the Xu–Raginsky bound and can remain finite even when $I(S; W) = +\infty$ (for example, when $W$ deterministically averages continuous Gaussian observations $Z_1, \dots, Z_n$ for $n \ge 2$).

## Depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)

## Proof depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)
- [Information-theoretic decoupling lemma via Donsker–Varadhan](decoupling-lemma-via-donsker-varadhan.md)
- [Xu–Raginsky mutual-information generalization bound](xu-raginsky-mutual-information-generalization-bound.md)

## Sources

- Y. Bu, S. Zou, and V. V. Veeravalli, *Tightening mutual information-based bounds on generalization error*, IEEE Journal on Selected Areas in Information Theory 1(1) (2020), 121–130, Propositions 1 and 2. <https://doi.org/10.1109/JSAIT.2020.2991139>
