# Ghost-sample identity for the expected population risk

Let $\mathcal Z$ and $\mathcal W$ be measurable spaces, $\mu$ a probability measure on $\mathcal Z$ and $n \ge 1$ an integer. Given an i.i.d. sample $S \sim \mu^{\otimes n}$, draw $W$ according to a Markov kernel $\kappa$ from $\mathcal Z^n$ to $\mathcal W$. Write $P_{S,W}$ for their joint law and $P_W$ for the output marginal (see [Joint law of a sample and a learned hypothesis](sample-hypothesis-law.md) and [Law of the learned hypothesis](hypothesis-law.md)).

Suppose the real loss $\ell : \mathcal W \times \mathcal Z \to \mathbb R$ is integrable under $P_W \otimes \mu$. Draw a fresh sample $\bar S=(\bar Z_1,\ldots,\bar Z_n)$ and a hypothesis $\bar W$ independently, with joint law $\mu^{\otimes n} \otimes P_W$. Then the learned hypothesis's expected population risk equals the expected empirical risk of this independent pair:

$$
\mathbb E_{P_{S,W}}[L_\mu(W)] = \mathbb E_{\mu^{\otimes n}\otimes P_W}[L_{\bar S}(\bar W)].
$$

Here $L_\mu(w)$ is the integral of $\ell(w,\cdot)$ against $\mu$ and $L_{\bar S}(w)$ is the average of $\ell(w,\bar Z_i)$ over the $n$ coordinates (see [Expected risk](../../risk.md) and [Empirical risk](../../empirical-risk.md)).

## Sources

- A. Xu and M. Raginsky, [*Information-theoretic analysis of generalization capability of learning algorithms*](https://proceedings.neurips.cc/paper/2017/file/ad71c82b22f4f65b9398f76d8be4c615-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §§3.1 and 3.2, p. 3: the product law and the replacement of population risk by mean empirical risk leading to equation (9). The paper takes a nonnegative loss; the identity here is for a real loss with the stated product integrability.
