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

**Derivation.** Differentiating the three equations at $(v_0/p_1, 0, v_0/p_1)$ gives $\partial \dot{v}_2 / \partial v_1 = 0$, $\partial \dot{v}_2 / \partial \theta_M = 0$, and $\partial \dot{\theta}_M / \partial v_2 = 0$, decoupling the silent coordinate. In the $(v_1, \theta_M)$ block, $p_1(2 v_1^* - \theta_M^*)/\tau_w = v_0/\tau_w$, $-p_1 v_1^*/\tau_w = -v_0/\tau_w$, and $2 p_1 v_1^*/(v_0 \tau_\theta) = 2/\tau_\theta$; notice that $p_1$ cancels identically from both trace and determinant. Since $\det J_{\mathrm{act}} > 0$ for all positive parameters, the Routh–Hurwitz criterion holds if and only if $\operatorname{tr} J_{\mathrm{act}} < 0$.

## Depends on

- [Selectivity fixed points of the adiabatic two-input BCM rule](bcm-selectivity-fixed-points-two-inputs.md)

## Proof depends on

- [Selectivity fixed points of the adiabatic two-input BCM rule](bcm-selectivity-fixed-points-two-inputs.md)

## Sources

- L. C. Udeigwe, P. W. Munro, and G. B. Ermentrout, "Emergent dynamical properties of the BCM learning rule," *Journal of Mathematical Neuroscience* 7(1) (2017), art. 2, §3.4: the Jacobian at the selective fixed point $z_1$ with $b = 0$ and $a = 1$, whose $(v_1, \theta)$ block is $J_{\mathrm{act}}$ (rescaled to $v_0 = 1$). <https://doi.org/10.1186/s13408-017-0044-6>
- N. Intrator and L. N. Cooper, "Objective function formulation of the BCM theory of visual cortical plasticity: statistical connections, stability conditions," *Neural Networks* 5(1) (1992), 3–17. <https://doi.org/10.1016/S0893-6080(05)80003-6>
