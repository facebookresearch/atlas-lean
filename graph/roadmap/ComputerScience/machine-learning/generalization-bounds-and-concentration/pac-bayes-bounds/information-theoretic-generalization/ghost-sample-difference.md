# Expected generalization error as a ghost-sample difference

Let $\mathcal Z$ and $\mathcal W$ be measurable spaces, $\mu$ a probability measure on $\mathcal Z$ and $n \ge 1$ an integer. Let $S=(Z_1,\ldots,Z_n) \sim \mu^{\otimes n}$ and draw $W$ from a Markov kernel $\kappa$ from $\mathcal Z^n$ to $\mathcal W$ given $S$. Write $P_{S,W}$ for their joint law and $P_W$ for the output marginal (see [Joint law of a sample and a learned hypothesis](sample-hypothesis-law.md) and [Law of the learned hypothesis](hypothesis-law.md)).

For a real loss $\ell : \mathcal W \times \mathcal Z \to \mathbb R$, suppose that

- $\ell$ is integrable under $P_W \otimes \mu$, and
- $(s,w) \mapsto \ell(w,s_i)$ is integrable under $P_{S,W}$ for every $i=1,\ldots,n$.

Write $L_s(w)$ for the average loss of $w$ on the sample $s$ (see [Empirical risk](../../empirical-risk.md)). For an independent pair $(\bar S,\bar W) \sim \mu^{\otimes n}\otimes P_W$, the quantity defined in [Expected generalization error of a randomized learning algorithm](expected-generalization-error-of-randomized-algorithm.md) satisfies

$$
\operatorname{gen}(\mu,\kappa) = \mathbb E[L_{\bar S}(\bar W)] - \mathbb E[L_S(W)].
$$

## Sources

- A. Xu and M. Raginsky, [*Information-theoretic analysis of generalization capability of learning algorithms*](https://proceedings.neurips.cc/paper/2017/file/ad71c82b22f4f65b9398f76d8be4c615-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §3.2, p. 3, equation (9). The paper takes a nonnegative loss; the formula here is for a real loss under the two integrability assumptions above.
