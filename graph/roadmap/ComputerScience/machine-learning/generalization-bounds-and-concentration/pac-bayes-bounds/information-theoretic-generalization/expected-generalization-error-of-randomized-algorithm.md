# Expected generalization error of a randomized learning algorithm

Let $\mathcal Z$ and $\mathcal W$ be measurable spaces, $\mu$ a probability measure on $\mathcal Z$, $n \ge 1$ an integer and $\ell : \mathcal W \times \mathcal Z \to \mathbb R$ a loss. For a sample $s=(z_1,\ldots,z_n)$ and a hypothesis $w$, write

$$
L_\mu(w) = \int \ell(w,z)\,d\mu(z), \qquad L_s(w) = \frac{1}{n}\sum_{i=1}^n \ell(w,z_i)
$$

for the population and sample risks, respectively (see [Expected risk](../../risk.md) and [Empirical risk](../../empirical-risk.md)).

A randomized learning algorithm draws $W$ from a Markov kernel $\kappa=P_{W\mid S}$ given an i.i.d. sample $S \sim \mu^{\otimes n}$. With $P_{S,W}$ as in [Joint law of a sample and a learned hypothesis](sample-hypothesis-law.md), its **expected generalization error** is

$$
\operatorname{gen}(\mu,\kappa) = \mathbb E_{P_{S,W}}[L_\mu(W)-L_S(W)] = \int \bigl(L_\mu(w)-L_s(w)\bigr)\,dP_{S,W}(s,w).
$$

The integral also defines $\operatorname{gen}(\mu,\kappa)$ for a kernel that is not Markov, without the probability interpretation. Each integral is zero if its own integrand is not integrable. No uniform convergence over $\mathcal W$ is assumed.

For a Markov kernel, let $P_W$ be the output marginal (see [Law of the learned hypothesis](hypothesis-law.md)). For a loss integrable under $P_W \otimes \mu$, see [Ghost-sample identity for the expected population risk](ghost-sample-identity.md). If each training loss $(s,w) \mapsto \ell(w,s_i)$ is also integrable under $P_{S,W}$, see [Expected generalization error as a ghost-sample difference](ghost-sample-difference.md).

## Sources

- A. Xu and M. Raginsky, [*Information-theoretic analysis of generalization capability of learning algorithms*](https://proceedings.neurips.cc/paper/2017/file/ad71c82b22f4f65b9398f76d8be4c615-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §1, p. 2, equations (1) to (4): the risks and their expected difference for a nonnegative loss and a Markov kernel. The real-valued loss and general kernel are conventions here, as is [the zero value for a nonintegrable function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L203).
- For the related selection bias of a data-dependent choice among finitely many estimators, see D. Russo and J. Zou, [*How much does your data exploration overfit? Controlling bias via information usage*](https://arxiv.org/pdf/1511.05219v3), accepted manuscript, arXiv:1511.05219v3 (2019), §II, p. 2. Journal edition: [IEEE Transactions on Information Theory 66(1) (2020), 302–323](https://doi.org/10.1109/TIT.2019.2945779), §II (not read; unverified).
