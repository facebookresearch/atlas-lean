# Certified distributional robustness via Wasserstein adversarial training

Penalizing the transport cost turns Wasserstein-robust training into a smooth problem when the loss is smooth and the penalty exceeds its curvature in the data, so SGD reaches approximate stationary points, and a weak-duality certificate bounds the population worst case.

**Theorem (certified distributional robustness via adversarial training).** Let $\Theta = \mathbb{R}^d$ and $\mathcal{Z} \subseteq \mathbb{R}^m$ be closed and convex, let $c : \mathcal{Z} \times \mathcal{Z} \to [0, \infty)$ be continuous with $c(z, z) = 0$ and $c(\cdot, z_0)$ $1$-strongly convex for every $z_0$ (Assumption A), and let the loss $\ell(\theta; z)$ have Lipschitz gradients in the sense $\|\nabla_\theta \ell(\theta; z) - \nabla_\theta \ell(\theta'; z)\| \le L_{\theta\theta} \|\theta - \theta'\|$, $\|\nabla_z \ell(\theta; z) - \nabla_z \ell(\theta; z')\| \le L_{zz} \|z - z'\|$, $\|\nabla_\theta \ell(\theta; z) - \nabla_\theta \ell(\theta; z')\| \le L_{\theta z} \|z - z'\|$ and $\|\nabla_z \ell(\theta; z) - \nabla_z \ell(\theta'; z)\| \le L_{z\theta} \|\theta - \theta'\|$ (Assumption B, with the $\ell_2$ norm). For $\gamma \ge 0$ let

$$
\phi_\gamma(\theta; z_0) = \sup_{z \in \mathcal{Z}} \bigl\{ \ell(\theta; z) - \gamma c(z, z_0) \bigr\}, \qquad F(\theta) = \mathbb{E}_{Z_0 \sim P_0}[\phi_\gamma(\theta; Z_0)].
$$

1. (Smoothness and convergence.) Let $\gamma > L_{zz}$, and assume that $F(\theta)$ is finite for every $\theta$ and that $\nabla F(\theta) = \mathbb{E}_{P_0} \nabla_\theta \phi_\gamma(\theta; Z_0)$, as holds for instance when $\ell$ is bounded or $\mathcal{Z}$ is compact. (Without such a premise $F$ can be infinite: for $\ell(\theta; z) = z^2$, $c(z, z_0) = (z - z_0)^2/2$, $\gamma > 2$ and a Cauchy $P_0$, the inner value is a positive multiple of $z_0^2$.) Then $z \mapsto \ell(\theta; z) - \gamma c(z, z_0)$ is $(\gamma - L_{zz})$-strongly concave with a unique maximizer $z^\star(\theta; z_0)$, and $F$ is $L_\phi$-smooth with $L_\phi = L_{\theta\theta} + L_{\theta z} L_{z\theta} / (\gamma - L_{zz})$. Run SGD $\theta^{t+1} = \theta^t - \alpha \nabla_\theta \ell(\theta^t; \hat z^t)$, where $\hat z^t$ is an $\epsilon$-approximate maximizer of the inner problem at a fresh sample $Z_0^t$, meaning that its inner objective is within $\epsilon$ of the supremum. Let $\Delta_F \ge F(\theta^0) - \inf_\theta F(\theta)$, assume $\mathbb{E}\|\nabla F(\theta) - \nabla_\theta \phi_\gamma(\theta; Z_0)\|_2^2 \le \sigma^2$ with $\sigma > 0$, and take $\alpha = \sqrt{\Delta_F / (L_\phi \sigma^2 T)}$ with $T \ge L_\phi \Delta_F / \sigma^2$, so that $\alpha \le 1/L_\phi$. Then

$$
\frac1T \sum_{t=0}^{T-1} \mathbb{E}\bigl\| \nabla F(\theta^t) \bigr\|_2^2 - \frac{4 L_{\theta z}^2}{\gamma - L_{zz}} \, \epsilon \le 4 \sigma \sqrt{\frac{L_\phi \Delta_F}{T}} .
$$

2. (Certificate.) If $|\ell| \le M_\ell$ on $\Theta \times \mathcal{Z}$, then there are numerical constants such that for fixed $t > 0$, with probability at least $1 - e^{-t}$, simultaneously for all $\theta \in \Theta$, $\rho \ge 0$ and $\gamma \ge 0$,

$$
\sup_{P : W_c(P, P_0) \le \rho} \mathbb{E}_P[\ell(\theta; Z)] \le \gamma \rho + \mathbb{E}_{\widehat P_n}[\phi_\gamma(\theta; Z)] + \epsilon_n(t),
$$

where $\epsilon_n(t)$ is the uniform deviation term of the source, of order $\sqrt{t / n}$ times $M_\ell$ plus a complexity term of the loss class.

The case $\sigma = 0$ is excluded from item 1 because the step size is not defined; a deterministic gradient method then applies. The inexactness $\epsilon$ of the inner maximization enters only through the explicit term on the left.

## Expansion

Strong concavity of the inner problem for $\gamma > L_{zz}$ gives a unique maximizer $z^\star(\theta)$ that is $L_{z\theta}/(\gamma - L_{zz})$-Lipschitz in $\theta$, and Danskin's theorem gives $\nabla_\theta \phi_\gamma(\theta; z_0) = \nabla_\theta \ell(\theta; z^\star(\theta))$, which yields the smoothness constant; the SGD analysis is the standard nonconvex one with a bias from the inexact maximizer. The certificate needs only weak duality: for any coupling of $P$ and $P_0$ with cost at most $\rho$, the pointwise inequality $\ell(\theta; z) \le \phi_\gamma(\theta; z_0) + \gamma c(z, z_0)$ integrates to $\mathbb{E}_P \ell \le \mathbb{E}_{P_0} \phi_\gamma + \gamma\rho$, and a uniform concentration bound replaces $P_0$ by $\widehat P_n$. Pages needed: strong concavity and Danskin's theorem, the Lipschitz maximizer lemma, the nonconvex SGD analysis with biased gradients, the pointwise weak-duality inequality for transport costs, and uniform concentration for bounded loss classes.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Sinha, H. Namkoong and J. C. Duchi, *Certifying some distributional robustness with principled adversarial training*, International Conference on Learning Representations (ICLR 2018), 2018, Assumptions A and B and Theorems 2 and 3, with numbering as in arXiv:1710.10571v5. [openreview.net](https://openreview.net/forum?id=Hk6kPgZA-)
