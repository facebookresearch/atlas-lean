# Local convergence of GAN training with gradient penalties

On the Dirac-GAN, unregularized simultaneous and alternating gradient descent do not converge to the equilibrium from any other starting point, while zero-centred gradient penalties make GAN training locally convergent under explicit nondegeneracy assumptions.

**Theorem (local convergence of GAN training).** For generator parameters $\theta \in \mathbb{R}^n$ and discriminator parameters $\psi \in \mathbb{R}^m$, let

$$
L(\theta, \psi) = \mathbb{E}_{p(z)}\bigl[ f\bigl( D_\psi(G_\theta(z)) \bigr) \bigr] + \mathbb{E}_{p_{\mathcal{D}}(x)}\bigl[ f\bigl( -D_\psi(x) \bigr) \bigr]
$$

with $f$ continuously differentiable, and let $v(\theta, \psi) = (-\nabla_\theta L, \nabla_\psi L)$. Simultaneous gradient descent with step $h > 0$ applies $F_h(\theta, \psi) = (\theta, \psi) + h v(\theta, \psi)$; alternating descent performs $n_g$ generator and $n_d$ discriminator steps in turn.

1. (Dirac-GAN.) Let $p_{\mathcal{D}} = \delta_0$, $G_\theta = \theta$ (so $p_\theta = \delta_\theta$) and $D_\psi(x) = \psi x$ on $\mathbb{R}$, and assume $f'(s) \ne 0$ for every $s \in \mathbb{R}$, as for the standard choice $f(s) = -\log(1 + e^{-s})$. Here $v(\theta, \psi) = f'(\theta\psi)(-\psi, \theta)$, so the unique stationary point is $(0, 0)$; if $f'$ vanishes somewhere, other stationary points exist (for $f(s) = s - s^2$, the point $(1, \frac12)$). At the equilibrium $(0, 0)$ the Jacobian of $v$ has eigenvalues $\pm f'(0) i$. For simultaneous descent the Jacobian of $F_h$ at $(0, 0)$ has eigenvalues $1 \pm h f'(0) i$, of modulus $\sqrt{1 + h^2 f'(0)^2} > 1$, and for every $h > 0$ and every initial point the norm of the iterates is nondecreasing; hence no iteration started at $(\theta_0, \psi_0) \ne (0, 0)$ converges to the equilibrium, which is fixed when started there. For alternating descent the Jacobian of the update at $(0, 0)$ has eigenvalues $1 - \frac{\alpha^2}{2} \pm \sqrt{(1 - \frac{\alpha^2}{2})^2 - 1}$ with $\alpha = \sqrt{n_g n_d} \, h f'(0)$: on the unit circle for $|\alpha| \le 2$, so there is no local linear convergence, and with a modulus exceeding one for $|\alpha| > 2$. A WGAN with clipped critic trained with a fixed step and a fixed number of critic updates per generator update does in general not converge to the equilibrium of the Dirac-GAN either.
2. (Gradient penalties.) Let $h(\psi) = \mathbb{E}_{p_{\mathcal{D}}}\bigl[ |D_\psi(x)|^2 + \|\nabla_x D_\psi(x)\|^2 \bigr]$, $g(\theta) = \mathbb{E}_{p_\theta}\bigl[ \nabla_\psi D_\psi(x) |_{\psi = \psi^*} \bigr]$, $\mathcal{M}_G = \{ \theta : p_\theta = p_{\mathcal{D}} \}$ and $\mathcal{M}_D = \{ \psi : h(\psi) = 0 \}$, and consider the vector fields $\tilde v_i$ obtained by subtracting from the discriminator's objective $R_1(\theta, \psi) = \frac{\gamma}{2} \mathbb{E}_{p_{\mathcal{D}}} \|\nabla D_\psi(x)\|^2$ or $R_2(\theta, \psi) = \frac{\gamma}{2} \mathbb{E}_{p_\theta} \|\nabla D_\psi(x)\|^2$, with $\gamma > 0$. Assume: (I) $p_{\theta^*} = p_{\mathcal{D}}$ and $D_{\psi^*} = 0$ in a neighbourhood of $\operatorname{supp} p_{\mathcal{D}}$; (II) $f'(0) \ne 0$ and $f''(0) < 0$; (III) there are balls $B_\epsilon(\theta^*)$, $B_\epsilon(\psi^*)$ in which $\mathcal{M}_G$ and $\mathcal{M}_D$ are $C^1$ manifolds, and $\partial_u^2 h(\psi^*) \ne 0$ for every $u$ not tangent to $\mathcal{M}_D$ at $\psi^*$, and $\partial_w g(\theta^*) \ne 0$ for every $w$ not tangent to $\mathcal{M}_G$ at $\theta^*$. Then for small enough step sizes, simultaneous and alternating gradient descent for $\tilde v_1$ and $\tilde v_2$ converge to $\mathcal{M}_G \times \mathcal{M}_D$ from every starting point in some neighbourhood of $(\theta^*, \psi^*)$, at least linearly.

## Expansion

For the Dirac-GAN the squared norm $\theta^2 + \psi^2$ is constant along the continuous-time flow, and the explicit Euler step adds a nonnegative second-order term, so the discrete iterates spiral outward; alternating updates give a symplectic-type map whose eigenvalues lie on the unit circle for small steps. With a gradient penalty, the Jacobian at an equilibrium has eigenvalues with negative real part in all directions transversal to $\mathcal{M}_G \times \mathcal{M}_D$, which is what Assumption III guarantees; a centre-manifold-type argument then gives local convergence to the manifold of equilibria at a linear rate. Pages needed: linear stability of discrete dynamical systems, the Dirac-GAN computations, the regularized Jacobian at an equilibrium, and local convergence to manifolds of fixed points.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Mescheder, A. Geiger and S. Nowozin, *Which training methods for GANs do actually converge?*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3481-3490, 2018; numbering of arXiv:1801.04406v4, Lemmas 2.2-2.5 and 3.1 and Theorem 4.1. <https://arxiv.org/abs/1801.04406v4>
