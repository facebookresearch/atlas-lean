# Simulation lemma for low-rank models with an absorbing known set

Let $M$ be a [low-rank MDP](low-rank-mdp.md) of dimension $d$ and horizon $H$ with $K$ actions, measurable true embeddings $\phi^\star_h, \mu^\star_h$, transition operators $T_h$, and a fixed start $x_0$ with a single action $a_0$. Let $\hat M$ be a model with the same start $x_0$ and first action $a_0$, given by measurable embeddings $\hat\phi_h, \hat\mu_h$, $h = 0, \dots, H-1$, whose kernels $\hat T_h(x' \mid x, a) = \langle \hat\phi_h(x,a), \hat\mu_h(x') \rangle$ are transition densities, and let $\Sigma_0, \dots, \Sigma_{H-1}$ be positive definite $d \times d$ matrices. Write $\lVert v \rVert_\Sigma^2 = v^{\mathsf T} \Sigma v$ and $\lVert \cdot \rVert_{\mathrm{TV}}$ for the [total variation distance](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md). Define the model errors

$$
\mathrm{err}_0 = \big\lVert \hat T_0(\cdot \mid x_0, a_0) - T_0(\cdot \mid x_0, a_0) \big\rVert_{\mathrm{TV}}^2, \qquad
\mathrm{err}_h(\Sigma_{h-1}) = \Big\lVert \int \mu^\star_{h-1}(x)\, \frac1K \sum_{a} \big\lVert \hat T_h(\cdot \mid x, a) - T_h(\cdot \mid x, a) \big\rVert_{\mathrm{TV}} \, dx \Big\rVert_{\Sigma_{h-1}}^2 \quad (h \ge 1),
$$

the known sets $\mathcal K_h = \{(x, a) : \phi^\star_h(x,a)^{\mathsf T} \Sigma_h^{-1} \phi^\star_h(x,a) \le 1\}$ for $h \ge 1$, with $\mathcal K_0$ containing $(x_0, a_0)$, for which $\phi^\star_0(x_0,a_0)^{\mathsf T} \Sigma_0^{-1} \phi^\star_0(x_0,a_0) \le 1$ is assumed as well, and the absorbing MDP $M_{\mathcal K}$. It agrees with $M$ except that at a step $h \ge 1$ a pair $(x, a) \notin \mathcal K_h$ moves to an absorbing state $x_{\mathrm{abs}}$ with a single action $a_{\mathrm{abs}}$ that loops forever; the pair $(x_{\mathrm{abs}}, a_{\mathrm{abs}})$ counts as known. Assume $\mathrm{err}_0 \le \varepsilon_{\mathrm{TV}}$ and $\mathrm{err}_h(\Sigma_{h-1}) \le \varepsilon_{\mathrm{TV}}$ for every $h \in \{1, \dots, H-1\}$. Let $f$ be a measurable function with values in $[0, 1]$ on state-action pairs and on $(x_{\mathrm{abs}}, a_{\mathrm{abs}})$, with $f(x_{\mathrm{abs}}, a_{\mathrm{abs}}) = 0$, and let $\pi$ be any measurable policy. Then for every $h \in \{0, \dots, H-1\}$,

$$
\mathbb{E}_\pi[f(x_h, a_h) \mid M_{\mathcal K}] - HK\sqrt{\varepsilon_{\mathrm{TV}}} \le \mathbb{E}_\pi[f(x_h, a_h) \mid \hat M] \le \mathbb{E}_\pi[f(x_h, a_h) \mid M_{\mathcal K}] + HK\sqrt{\varepsilon_{\mathrm{TV}}} + \sum_{h'=0}^{h-1} \mathbb{P}\big[(x_{h'}, a_{h'}) \notin \mathcal K_{h'} \mid \pi, M_{\mathcal K}\big].
$$

## Depends on

- [Low-rank MDP](low-rank-mdp.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020). Numbers from the authors' version arXiv:2006.10814v2: Appendix B, the definitions of $\mathrm{err}_h$, $\mathcal K_h$ and $M_{\mathcal K}$ before Lemma 6, Lemma 6 and its proof, and Corollary 5 (where the error terms arise). <https://arxiv.org/abs/2006.10814v2>
