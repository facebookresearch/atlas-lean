# Threshold-timescale stability criterion for dynamic BCM plasticity

When the quadratic BCM sliding threshold evolves dynamically with finite time constant, a selective fixed point is linearly asymptotically stable if and only if the threshold relaxation time is strictly shorter than the effective weight-plasticity time scale.

**Theorem.** Consider the full dynamic quadratic BCM system ($\tau_w > 0$, $\tau_\theta > 0$, $v_0 > 0$) on two orthonormal inputs $u^{(1)}, u^{(2)}$ with probabilities $p_1, p_2 > 0$, $p_1 + p_2 = 1$:

$$
\tau_w \dot{v}_k = p_k v_k(v_k - \theta_M) \quad (k = 1, 2), \qquad \tau_\theta \dot{\theta}_M = -\theta_M + \frac{p_1 v_1^2 + p_2 v_2^2}{v_0}.
$$

At the selective equilibrium $(v_1^*, v_2^*, \theta_M^*) = (v_0/p_1, 0, v_0/p_1)$, the silent mode $v_2$ decouples with strictly negative eigenvalue $-(p_2/p_1)(v_0/\tau_w) < 0$, and the active-threshold $2 \times 2$ Jacobian block is

$$
J_{\mathrm{act}} = \begin{pmatrix} v_0 / \tau_w & -v_0 / \tau_w \\ 2 / \tau_\theta & -1 / \tau_\theta \end{pmatrix},
$$

with determinant $\det J_{\mathrm{act}} = v_0 / (\tau_w \tau_\theta) > 0$ and trace $\operatorname{tr} J_{\mathrm{act}} = v_0 / \tau_w - 1 / \tau_\theta$. Consequently, the selective equilibrium is linearly asymptotically stable (hence locally asymptotically stable) if and only if

$$
\tau_\theta < \frac{\tau_w}{v_0},
$$

has purely imaginary eigenvalues $\pm i\sqrt{v_0 / (\tau_w \tau_\theta)}$ at the Hopf boundary $\tau_\theta = \tau_w / v_0$, and is linearly unstable for $\tau_\theta > \tau_w / v_0$.

## Sources

- L. C. Udeigwe, P. W. Munro, and G. B. Ermentrout, "Emergent dynamical properties of the BCM learning rule," *Journal of Mathematical Neuroscience* 7(1) (2017), art. 2, §3.4: the Jacobian at the selective fixed point $z_1$ with $b = 0$ and $a = 1$, whose $(v_1, \theta)$ block is $J_{\mathrm{act}}$ (rescaled to $v_0 = 1$). <https://doi.org/10.1186/s13408-017-0044-6>
- N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual cortical plasticity: statistical connections, stability conditions," *Neural Networks* 5(1) (1992), 3–17. <https://doi.org/10.1016/S0893-6080(05)80003-6>
