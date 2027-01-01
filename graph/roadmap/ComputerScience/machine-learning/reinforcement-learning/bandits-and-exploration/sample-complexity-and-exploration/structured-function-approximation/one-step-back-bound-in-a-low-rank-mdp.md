# One-step-back bound for expectations in a low-rank MDP

Let $M$ be a [low-rank MDP](low-rank-mdp.md) of dimension $d$ and horizon $H$ with $K$ actions and embeddings $\phi^\star_h,\mu^\star_h$, let $1\le h\le H-1$, and let $f\colon\mathcal X\times\mathcal A\to[0,1]$ be measurable. Let $\pi$ and $\rho$ be policies, where $\rho$ may also be a mixture of policies, let $\lambda>0$ and

$$
\Sigma=\lambda I+\mathbb E_\rho\bigl[\phi^\star_{h-1}(x_{h-1},a_{h-1})\,\phi^\star_{h-1}(x_{h-1},a_{h-1})^{\mathsf T}\bigr].
$$

Then

$$
\mathbb E_\pi\bigl[f(x_h,a_h)\bigr]\le\mathbb E_\pi\Bigl[\bigl\lVert\phi^\star_{h-1}(x_{h-1},a_{h-1})\bigr\rVert_{\Sigma^{-1}}\Bigr]\cdot\sqrt{\,\mathbb E_\rho\Bigl[\sum_{a\in\mathcal A}f(x_h,a)^2\Bigr]+\lambda d\,},
$$

where $\lVert v\rVert_{\Sigma^{-1}}=\sqrt{v^{\mathsf T}\Sigma^{-1}v}$, and $\mathbb E_\pi$, $\mathbb E_\rho$ are expectations over trajectories of $\pi$ and of $\rho$ in $M$.

The sum over the actions is $K$ times the expectation for a uniformly random action at step $h$ after following $\rho$. So a function that is small on average for such data is small for every policy $\pi$ whose features at step $h-1$ are covered by $\Sigma$.

## Depends on

- [Low-rank MDP](low-rank-mdp.md)

## Proof depends on

- [Jensen's inequality](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Expansion

A good expansion writes the left side as a linear function of $\phi^\star_{h-1}$ and applies the Cauchy–Schwarz inequality for the inner product of $\Sigma$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix B, Lemma 6 and its proof, for the use of such a step in the simulation lemma. The form given here and its proof are derived here.
