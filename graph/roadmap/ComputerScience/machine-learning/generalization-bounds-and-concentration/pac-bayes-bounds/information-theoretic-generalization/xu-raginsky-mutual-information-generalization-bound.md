# Xu–Raginsky mutual-information generalization bound

If the loss $\ell(w, Z)$ is $\sigma$-sub-Gaussian under $Z \sim \mu$ for every fixed hypothesis $w$, then the expected generalization error of any learning algorithm is bounded in magnitude by $\sqrt{2 \sigma^2 I(S; W) / n}$.

Let $n \ge 1$, let $S = (Z_1, \dots, Z_n) \sim \mu^{\otimes n}$ be an i.i.d. sample, and let $P_{W \mid S}$ be a randomized learning algorithm outputting $W \in \mathcal{W}$. Suppose there exists $\sigma > 0$ such that for every fixed $w \in \mathcal{W}$, the random variable $\ell(w, Z)$ with $Z \sim \mu$ is $\sigma$-sub-Gaussian:

$$
\log \mathbb{E}_{Z \sim \mu}\Bigl[\exp\Bigl(\lambda \bigl(\ell(w, Z) - L_\mu(w)\bigr)\Bigr)\Bigr] \le \frac{\lambda^2 \sigma^2}{2} \qquad \text{for all } \lambda \in \mathbb{R}.
$$

Then the expected generalization error satisfies

$$
\bigl|\operatorname{gen}(\mu, P_{W \mid S})\bigr| = \bigl|\mathbb{E}[L_\mu(W) - L_S(W)]\bigr| \le \sqrt{\frac{2 \sigma^2}{n} \, I(S; W)},
$$

where $I(S; W)$ is the mutual information $D_{\mathrm{KL}}(P_{S, W} \,\|\, \mu^{\otimes n} \otimes P_W)$ in nats between the training sample $S$ and the output hypothesis $W$.

In particular, for any $[a, b]$-bounded loss, Hoeffding's lemma gives $\sigma = (b - a)/2$, yielding the bound $(b - a) \sqrt{I(S; W) / (2n)}$. The proof notes that for independent $(\bar{S}, \bar{W}) \sim \mu^{\otimes n} \otimes P_W$, conditioning on $\bar{W} = w$ makes $L_{\bar{S}}(w) - L_\mu(w)$ an average of $n$ independent $\sigma$-sub-Gaussian variables, hence $(\sigma / \sqrt{n})$-sub-Gaussian, and applies the Donsker–Varadhan decoupling lemma.

## Depends on

- [Mutual information of a joint probability measure](../../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Joint law of a sample and a learned hypothesis](sample-hypothesis-law.md)
- [Law of the learned hypothesis](hypothesis-law.md)
- [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md)

## Proof depends on

- [Expected generalization error as a ghost-sample difference](ghost-sample-difference.md), for a loss that also satisfies that page's two integrability assumptions: $\ell$ integrable under $P_W \otimes \mu$, and each $(s,w) \mapsto \ell(w,s_i)$ integrable under $P_{S,W}$. These are hypotheses beyond the sub-Gaussian condition above.
- [Information-theoretic decoupling lemma via Donsker–Varadhan](decoupling-lemma-via-donsker-varadhan.md)

## Sources

- A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of learning algorithms*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorem 1. <https://proceedings.neurips.cc/paper/2017/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html>
