# Gaussian variational inference as a Bures-Wasserstein gradient flow

Minimizing the Kullback-Leibler divergence to a target over Gaussian laws along the Bures-Wasserstein gradient flow gives explicit ODEs for mean and covariance, converging exponentially for strongly log-concave targets.

**Theorem (Lambert–Chewi–Bach–Bonnabel–Rigollet).** Let $\pi\propto e^{-V}$ on $\mathbb{R}^d$ with $V\in C^2$ and $\alpha I\preceq\nabla^2V\preceq\beta I$ for some $\alpha\ge0$ and $\beta<\infty$, so that $E_p|V|<\infty$ and $\mathrm{KL}(p\|\pi)<\infty$ for every nondegenerate Gaussian $p$. Let $\mathrm{BW}(\mathbb{R}^d)$ be the nondegenerate Gaussians with the Wasserstein-2 metric. Then:

1. The Wasserstein gradient flow of $\mathrm{KL}(\cdot\|\pi)$ restricted to $\mathrm{BW}(\mathbb{R}^d)$, from any $p_0=N(m_0,\Sigma_0)$, exists, is unique, and is given by $p_t=N(m_t,\Sigma_t)$ with

$$
\dot m_t=-E_{p_t}[\nabla V],\qquad\dot\Sigma_t=2I-E_{p_t}[\nabla^2V]\,\Sigma_t-\Sigma_t\,E_{p_t}[\nabla^2V] .
$$

2. If $\alpha>0$, the minimizer $\hat\pi=\arg\min_{p\in\mathrm{BW}}\mathrm{KL}(p\|\pi)$ exists and is unique, and $W_2^2(p_t,\hat\pi)\le e^{-2\alpha t}W_2^2(p_0,\hat\pi)$ and $\mathrm{KL}(p_t\|\pi)-\mathrm{KL}(\hat\pi\|\pi)\le e^{-2\alpha t}\{\mathrm{KL}(p_0\|\pi)-\mathrm{KL}(\hat\pi\|\pi)\}$; if $\alpha=0$ and a minimizer exists, $\mathrm{KL}(p_t\|\pi)-\mathrm{KL}(\hat\pi\|\pi)\le W_2^2(p_0,\hat\pi)/(2t)$.

The upper Hessian bound is a modelling hypothesis here: for $V(x)=e^{x^4}+x^2$, which is smooth and strongly convex, every nondegenerate Gaussian has infinite $E\,V$ and infinite KL to $\pi$, so the objective and the flow are undefined. The minimizer satisfies $E_{\hat\pi}\nabla V=0$ and $E_{\hat\pi}\nabla^2V=\hat\Sigma^{-1}$.

## Expansion

Identify $\mathcal{G}$ with $\mathbb{R}^d\times$ positive definite matrices and describe its Bures–Wasserstein Riemannian structure as a submanifold of Wasserstein space. Compute the Wasserstein gradient of $\operatorname{KL}(\cdot\|\pi)$ and project it onto affine vector fields, which yields the ODEs via Stein's identities for Gaussians. Prove geodesic $\alpha$-convexity of $\operatorname{KL}(\cdot\|\pi)$ on $\mathcal{G}$ for $\alpha$-strongly convex $V$ and deduce the contraction and function-value bounds by the standard theory of gradient flows of geodesically convex functionals.

## Depends on

- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Finite Kullback–Leibler formula](../../mean-field-variational-inference/kl.md)
- [Convergence of the JKO scheme to the Fokker–Planck equation](../../../../../MeasureTheory/optimal-transport/wasserstein-gradient-flows-and-the-jko-scheme/jko-scheme/tendsto-jko-fokker-planck.md)

## Sources

- M. Lambert, S. Chewi, F. Bach, S. Bonnabel and P. Rigollet, *Variational inference via Wasserstein gradient flows*, Advances in Neural Information Processing Systems 35 (NeurIPS 2022), [https://proceedings.neurips.cc/paper_files/paper/2022/hash/5d087955ee13fe9a7402eedec879b9c3-Abstract-Conference.html](https://proceedings.neurips.cc/paper_files/paper/2022/hash/5d087955ee13fe9a7402eedec879b9c3-Abstract-Conference.html).
