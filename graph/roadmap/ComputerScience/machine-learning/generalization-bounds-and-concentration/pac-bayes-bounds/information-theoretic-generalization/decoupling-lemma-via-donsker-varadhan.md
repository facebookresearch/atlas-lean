# Information-theoretic decoupling lemma via Donsker–Varadhan

For any joint pair $(X, Y)$ with finite mutual information and independent copy $(\bar{X}, \bar{Y})$ with the same marginals, if $f(\bar{X}, \bar{Y})$ is $\sigma$-sub-Gaussian, then the expectation gap is at most $\sqrt{2 \sigma^2 I(X; Y)}$.

Let $(X, Y)$ be a pair of random variables taking values in measurable spaces $\mathcal{X} \times \mathcal{Y}$ with joint law $P_{X, Y}$ and marginals $P_X, P_Y$, and let $(\bar{X}, \bar{Y}) \sim P_X \otimes P_Y$ be independent with the same marginals. Let $I(X; Y) = D_{\mathrm{KL}}(P_{X, Y} \,\|\, P_X \otimes P_Y)$ denote their mutual information in $[0, \infty]$.

Let $f : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$ be a measurable function such that $f(\bar{X}, \bar{Y})$ is $\sigma$-sub-Gaussian for some $\sigma \ge 0$:

$$
\log \mathbb{E}\Bigl[\exp\Bigl(\lambda \bigl(f(\bar{X}, \bar{Y}) - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr)\Bigr)\Bigr] \le \frac{\lambda^2 \sigma^2}{2} \qquad \text{for all } \lambda \in \mathbb{R}.
$$

If $I(X; Y) < \infty$, then $f(X, Y)$ is integrable and satisfies

$$
\bigl|\mathbb{E}[f(X, Y)] - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr| \le \sqrt{2 \sigma^2 I(X; Y)}.
$$

The proof applies the Donsker–Varadhan variational inequality to $g = \lambda (f - \mathbb{E}[f(\bar{X}, \bar{Y})])$ for every $\lambda \in \mathbb{R}$:

$$
\lambda \bigl(\mathbb{E}[f(X, Y)] - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr) \le I(X; Y) + \frac{1}{2} \lambda^2 \sigma^2,
$$

and optimizes over $\lambda$.

## Depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Donsker–Varadhan variational formula](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Proof depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Donsker–Varadhan variational formula](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)
- [Donsker–Varadhan inequality for bounded test functions](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integral-sub-log-integral-exp-le-to-real.md)

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Lemma 1. <https://proceedings.neurips.cc/paper/2017/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html>
- D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via information usage*, IEEE Transactions on Information Theory 66(1) (2020), 302–323, Proposition 1. <https://doi.org/10.1109/TIT.2019.2945779>
