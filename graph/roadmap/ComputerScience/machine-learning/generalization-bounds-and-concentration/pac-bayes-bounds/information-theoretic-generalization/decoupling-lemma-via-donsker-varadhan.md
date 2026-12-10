# Information-theoretic decoupling lemma via Donsker–Varadhan

For any joint pair $(X, Y)$ with finite mutual information and independent copy $(\bar{X}, \bar{Y})$ with the same marginals, if $f(\bar{X}, \bar{Y})$ is $\sigma$-sub-Gaussian, then the expectation gap is at most $\sqrt{2 \sigma^2 I(X; Y)}$.

Let $(X, Y)$ be a pair of random variables taking values in measurable spaces $\mathcal{X} \times \mathcal{Y}$ with joint law $P_{X, Y}$ and marginals $P_X, P_Y$, and let $(\bar{X}, \bar{Y}) \sim P_X \otimes P_Y$ be independent with the same marginals. Let $I(X; Y) = D_{\mathrm{KL}}(P_{X, Y} \,\|\, P_X \otimes P_Y)$ be their mutual information in nats, using natural logarithms. The [mutual information in bits](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md) is $I(X;Y)/\ln 2$.

Let $f : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}$ be a measurable function such that $f(\bar{X}, \bar{Y})$ is $\sigma$-sub-Gaussian for some $\sigma \ge 0$. For each real $\lambda$, the centered exponential moment is finite and satisfies

$$
\log \mathbb{E}\Bigl[\exp\Bigl(\lambda \bigl(f(\bar{X}, \bar{Y}) - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr)\Bigr)\Bigr] \le \frac{\lambda^2 \sigma^2}{2} \qquad \text{for all } \lambda \in \mathbb{R}.
$$

If $I(X; Y) < \infty$, then $f(X, Y)$ is integrable and satisfies

$$
\bigl|\mathbb{E}[f(X, Y)] - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr| \le \sqrt{2 \sigma^2 I(X; Y)}.
$$

After establishing integrability under the joint law by truncating $|f|$, the proof applies the Donsker–Varadhan inequality to $g = \lambda (f - \mathbb{E}[f(\bar{X}, \bar{Y})])$ for every $\lambda \in \mathbb{R}$ to obtain

$$
\lambda \bigl(\mathbb{E}[f(X, Y)] - \mathbb{E}[f(\bar{X}, \bar{Y})]\bigr) \le I(X; Y) + \frac{1}{2} \lambda^2 \sigma^2,
$$

and optimizes over $\lambda$.

## Informally uses

- [Donsker–Varadhan inequality for bounded test functions](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integral-sub-log-integral-exp-le-to-real.md) for the truncations.
- [Donsker–Varadhan inequality, integral form](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integral-sub-log-integral-exp-le-integra.md) for the centered expectation gap.

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Lemma 1. <https://proceedings.neurips.cc/paper/2017/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html>
- D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via information usage*, IEEE Transactions on Information Theory 66(1) (2020), 302–323, Proposition 1. <https://doi.org/10.1109/TIT.2019.2945779>
