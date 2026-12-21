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

- Define, for $\mu\in\mathcal M_+(\mathbb R^p)$ with finite second moment, the projected measure $h^2(\mu)\in\mathcal M_+(S^{p-1})$ by $\int_{S^{p-1}}\varphi\,dh^2(\mu)=\int_{\mathbb R^p}|u|^2\varphi(u/|u|)\,d\mu(u)$ for every bounded continuous $\varphi\colon S^{p-1}\to\mathbb R$, measures on $S^{p-1}$ being read as measures on $\mathbb R^p$ concentrated on the sphere (Chizat and Bach, 2018, arXiv:1805.09545v2, Appendix A.2, the $2$-homogeneous case).
- Prove that $\int\Phi\,d\mu=\int\Phi\,dh^2(\mu)$ for every $\mu\in\mathcal M_+(\mathbb R^p)$ with finite second moment (used without proof in Chizat and Bach, 2018, arXiv:1805.09545v2, proof of Lemma C.2).
- Prove that a measure $\mu\in\mathcal M_+(\mathbb R^p)$ with $F(\mu)<\infty$ minimizes $F$ over $\mathcal M_+(\mathbb R^p)$ if and only if the potential $\Psi(u;\mu)=\langle R'(\int\Phi\,d\mu),\Phi(u)\rangle$ satisfies $\Psi(u;\mu)\ge0$ for all $u\in\mathbb R^p$ and $\Psi(u;\mu)=0$ for $\mu$-almost every $u$ (Chizat and Bach, 2018, arXiv:1805.09545v2, Proposition 3.1 and Appendix C.1).
- Prove that the velocity field $-\nabla_u\Psi(u;\mu_t)$ of the Wasserstein gradient flow at $u=r\theta$ with $r>0$ and $\theta\in S^{p-1}$ has radial component $-2r\,\Psi(\theta;\mu_t)$ and tangential component $-r\,\nabla_{S^{p-1}}\Psi(\theta;\mu_t)$ (stated without proof in Chizat and Bach, 2018, arXiv:1805.09545v2, proof of Lemma C.3).
- Prove that if the support of $\mu_0$ is a closed subset of $B(0,r_b)$ that separates $r_aS^{p-1}$ from $r_bS^{p-1}$ for some $0<r_a<r_b$, then for every $t>0$ the support of $\mu_t$ is a closed subset of some ball $B(0,r_b')$ that separates $r_a'S^{p-1}$ from $r_b'S^{p-1}$ for some $0<r_a'<r_b'$ (Chizat and Bach, 2018, arXiv:1805.09545v2, Lemma C.10 and Proposition C.11).
- Prove that if $(\mu_t)_{t\ge0}$ converges to $\mu_\infty$ in $W_2$, then $h^2(\mu_t)$ converges weakly to $h^2(\mu_\infty)$ (stated without proof in Chizat and Bach, 2018, arXiv:1805.09545v2, Appendix C.4, after Theorem C.16).
- Prove that if $h^2(\mu_t)$ converges weakly to $\nu\in\mathcal M_+(S^{p-1})$, then $\Psi(\cdot;\nu)$ vanishes $\nu$-almost everywhere (Chizat and Bach, 2018, arXiv:1805.09545v2, Lemma C.3).
- Prove that if $\Psi(\cdot;\nu)$ takes a negative value, then there are $\varepsilon>0$ and a set $A=\{r\theta : r>0,\ \theta\in K\}$, where $K$ is the $(-\eta)$-sublevel set of the restriction of $\Psi(\cdot;\nu)$ to $S^{p-1}$ for some $\eta>0$, such that every Wasserstein gradient flow $(\mu_t)$ of $F$ with $\|h^2(\nu)-h^2(\mu_{t_0})\|_{\mathrm{BL}}<\varepsilon$ and $\mu_{t_0}(A)>0$ for some $t_0\ge0$ has $\|h^2(\nu)-h^2(\mu_{t_1})\|_{\mathrm{BL}}\ge\varepsilon$ for some $t_1>t_0$ (Chizat and Bach, 2018, arXiv:1805.09545v2, Proposition C.1).
- Prove that if $h^2(\mu_t)$ converges weakly to $\nu$ and the support of $\mu_0$ separates $r_aS^{p-1}$ from $r_bS^{p-1}$, then $\Psi(\theta;\nu)\ge0$ for all $\theta\in S^{p-1}$ (Chizat and Bach, 2018, arXiv:1805.09545v2, proof of Theorem C.16).
- Prove that if $h^2(\mu_t)$ converges weakly and the support of $\mu_0$ separates $r_aS^{p-1}$ from $r_bS^{p-1}$, then $F(\mu_t)\to\min_{\mathcal M_+(\mathbb R^p)}F$ (Chizat and Bach, 2018, arXiv:1805.09545v2, Theorem C.16).
- Prove that if $F(\mu_t)\to\min_{\mathcal M_+(\mathbb R^p)}F$ and the empirical measures $\mu_{m,0}$ of classical gradient flows initialized in $B(0,r_b)$ converge to $\mu_0$ in $W_2$, then $\lim_{t\to\infty}\lim_{m\to\infty}F(\mu_{m,t})=\lim_{m\to\infty}\lim_{t\to\infty}F(\mu_{m,t})=\min F$ (Chizat and Bach, 2018, arXiv:1805.09545v2, Lemma C.15).
- Prove that for measures supported in a fixed ball $B(0,r_b)$, weak convergence of $\mu_{m,0}$ to $\mu_0$ implies convergence in $W_2$ (used without proof in Chizat and Bach, 2018, arXiv:1805.09545v2, Theorem 3.3).

## Sources

- L. Chizat and F. Bach, *On the global convergence of gradient descent for over-parameterized models using optimal transport*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Theorem 3.3. <https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html>
- arXiv:1805.09545v2 (2018), read; published as L. Chizat and F. Bach, *Advances in Neural Information Processing Systems* 31 (NeurIPS 2018).
