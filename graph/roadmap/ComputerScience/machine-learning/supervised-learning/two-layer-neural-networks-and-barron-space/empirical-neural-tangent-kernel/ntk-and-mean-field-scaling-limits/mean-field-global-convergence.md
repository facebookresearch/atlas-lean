# Global convergence of mean-field Wasserstein gradient flow

If the Wasserstein-2 gradient flow of a 2-homogeneous convex-in-measure risk initialized with a sphere-separating support converges in $W_2$ to $\mu_\infty$, then $\mu_\infty$ minimizes the risk over all nonnegative measures.

Let $p \ge 2$, let $\Theta = \mathbb{R}^p$, let $\mathcal{F}$ be a separable Hilbert space, and consider the mean-field risk $F(\mu) = R\bigl(\int_{\Theta} \Phi(\theta)\, d\mu(\theta)\bigr)$, where:

1. the feature map $\Phi : \mathbb{R}^p \to \mathcal{F}$ is positively $2$-homogeneous ($\Phi(r u) = r^2 \Phi(u)$ for $r \ge 0$) and differentiable with locally Lipschitz differential $d\Phi$;
2. the loss $R : \mathcal{F} \to [0, \infty)$ is convex and differentiable, with differential $dR$ Lipschitz on bounded sets and bounded on sublevel sets;
3. (**Sard-type regularity**) for every $f \in \mathcal{F}$ of the form $f = R'\bigl(\int \Phi\, d\mu\bigr)$ with $\mu \in \mathcal{M}_+(\mathbb{R}^p)$, the set of regular values of $\theta \in S^{p-1} \mapsto \langle f, \Phi(\theta) \rangle$ is dense in its range.

Let $(\mu_t)_{t \ge 0}$ be a Wasserstein-2 gradient flow of $F$ such that, for some $0 < r_a < r_b$, the support of $\mu_0$ is contained in the ball $B(0, r_b)$ and separates the spheres $r_a S^{p-1}$ and $r_b S^{p-1}$ (every continuous path from one sphere to the other meets it). If $\mu_t$ converges in $W_2$ to a limit $\mu_\infty$, then $\mu_\infty$ is a global minimizer of $F$ over the nonnegative finite Radon measures $\mathcal{M}_+(\mathbb{R}^p)$. In particular, if $(\mu_{m,t})_{m \in \mathbb{N}, t \ge 0}$ are the empirical measures of classical gradient flows of $m$ particles initialized in $B(0, r_b)$ with $\mu_{m,0}$ converging weakly to $\mu_0$, then

$$
\lim_{t, m \to \infty} F(\mu_{m,t}) = \min_{\mu \in \mathcal{M}_+(\mathbb{R}^p)} F(\mu),
$$

where the limits in $t$ and $m$ can be interchanged. The $W_2$ convergence of $\mu_t$ is a hypothesis, not a conclusion.

## Depends on

- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Empirical law of the first n terms of a sequence](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Proof depends on

- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)
- [Empirical law as an average of point masses](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law-eq.md)

## Expansion

A complete expansion formalizes the topological barrier argument of Chizat and Bach (2018), with the potential $\Psi(u; \mu) = \langle R'(\int \Phi\, d\mu), \Phi(u) \rangle$:

1. **Conic reformulation on $S^{p-1}$.** Lift 2-homogeneous Wasserstein gradient flow to nonnegative Radon measures on the unit sphere $S^{p-1}$ with radial mass growth governed by $-\Psi(u; \mu_t)$ and angular velocity $-\nabla_{S^{p-1}} \Psi(u; \mu_t)$.
2. **Survival of sphere-separating support.** Prove via homeomorphic transport along the locally Lipschitz flow that $\operatorname{supp}(\mu_t)$ maintains the topological separation property for all finite times $t \ge 0$.
3. **Eliminating negative-potential regions at the limit.** Show that if the limiting potential $\Psi(\cdot; \mu_\infty)$ were strictly negative somewhere on $S^{p-1}$, Morse/Sard regularity would trap positive mass in an attracting sublevel set where radial mass grows exponentially, contradicting $W_2$ convergence to $\mu_\infty$.

## Sources

- L. Chizat and F. Bach, *On the global convergence of gradient descent for over-parameterized models using optimal transport*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Theorem 3.3. <https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html>
