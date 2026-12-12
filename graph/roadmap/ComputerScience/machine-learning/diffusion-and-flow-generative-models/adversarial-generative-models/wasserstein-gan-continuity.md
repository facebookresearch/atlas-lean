# Continuity of the Wasserstein-1 GAN objective

For generators continuous in their parameters, the Wasserstein-1 distance to the data law is continuous in the parameters, and under integrable local Lipschitz regularity it is differentiable almost everywhere, whereas Jensen–Shannon and Kullback–Leibler objectives can be discontinuous.

**Theorem (continuity of the Wasserstein GAN objective).** Let $(\mathcal{X}, d)$ be a compact metric space, $P_r$ a probability measure on $\mathcal{X}$, $Z$ a random variable on a space $\mathcal{Z}$, and $g : \mathcal{Z} \times \mathbb{R}^k \to \mathcal{X}$, $(z, \theta) \mapsto g_\theta(z)$, measurable, with $P_\theta$ the law of $g_\theta(Z)$. Let $W(P, Q) = \inf_{\gamma \in \Pi(P, Q)} \mathbb{E}_{(x, y) \sim \gamma}\, d(x, y)$ be the Wasserstein-1 distance.

1. If $\theta \mapsto g_\theta(z)$ is continuous for every $z$, then $\theta \mapsto W(P_r, P_\theta)$ is continuous.
2. If $\mathcal{X} \subseteq \mathbb{R}^n$ with the Euclidean metric and $g$ is locally Lipschitz in $\theta$ with local Lipschitz constants $L(\theta, z)$ such that $\mathbb{E}_Z L(\theta, Z) < \infty$ for every $\theta$, then $\theta \mapsto W(P_r, P_\theta)$ is continuous everywhere and differentiable almost everywhere.
3. Both statements fail for the Jensen–Shannon divergence and for both Kullback–Leibler divergences: for $P_r$ uniform on $\{0\} \times [0, 1]$ and $P_\theta$ uniform on $\{\theta\} \times [0, 1]$ in $\mathbb{R}^2$, one has $W(P_r, P_\theta) = |\theta|$, while the Jensen–Shannon divergence equals $\log 2$ and both Kullback–Leibler divergences are $+\infty$ for $\theta \ne 0$.

The dual formula $W(P, Q) = \sup_{\operatorname{Lip}(f) \le 1} \mathbb{E}_P f - \mathbb{E}_Q f$ and the equivalence of $W$-convergence with weak convergence on compact spaces, where moments are automatically bounded, are existing results linked below and are not part of this page.

## Expansion

Continuity follows from the coupling bound $W(P_\theta, P_{\theta'}) \le \mathbb{E}\, d(g_\theta(Z), g_{\theta'}(Z))$, the triangle inequality for $W$ and dominated convergence on the compact space; local Lipschitz regularity with an integrable constant makes $W(P_r, P_\theta)$ locally Lipschitz in $\theta$, and Rademacher's theorem gives almost-everywhere differentiability. The counterexample has disjoint supports for $\theta \ne 0$, which makes the divergences constant or infinite. Pages needed: the coupling bound, the triangle inequality for Wasserstein distances, Rademacher's theorem, and the parallel-segments example.

## Depends on

- [Kantorovich duality on compact metric spaces](../../../../MeasureTheory/optimal-transport/kantorovich-duality/kantorovich-duality-compact.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [The Wasserstein distance metrizes weak convergence in $P_p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)

## Proof depends on

- [Kantorovich duality on compact metric spaces](../../../../MeasureTheory/optimal-transport/kantorovich-duality/kantorovich-duality-compact.md)
- [Kantorovich–Rubinstein formula](../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [The Wasserstein distance metrizes weak convergence in $P_p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-convergence/tendsto-wasserstein-iff.md)

## Sources

- M. Arjovsky, S. Chintala and L. Bottou, *Wasserstein generative adversarial networks*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 214-223, 2017; numbering of arXiv:1701.07875v3, Theorems 1 and 2. <https://arxiv.org/abs/1701.07875v3>
