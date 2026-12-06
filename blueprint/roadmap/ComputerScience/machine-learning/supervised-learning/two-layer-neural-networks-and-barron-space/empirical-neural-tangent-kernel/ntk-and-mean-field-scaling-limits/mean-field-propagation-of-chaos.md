# Propagation of chaos for mean-field SGD on two-layer networks

On any fixed horizon $[0, T]$, the empirical parameter measure of width-$m$ online SGD with step size $\varepsilon \le 1$ concentrates around the deterministic mean-field PDE solution at rate $C e^{CT} \sqrt{1/m \vee \varepsilon} \sqrt{d + \log(m/\varepsilon)}$.

Under the smoothness, boundedness, and sub-Gaussian data regularity assumptions of Mei, Montanari, and Nguyen (2018) on the activation and potential $(V, U)$, let $(\mu_t)_{t \in [0, T]}$ ($T > 0$) be the unique solution of the mean-field PDE initialized at $\mu_0 \in \mathcal{P}_2(\Theta)$ with sub-Gaussian initial law in parameter dimension $d = \dim(\Theta) \ge 1$.

Draw i.i.d. initial neurons $\theta_1^{(0)}, \dots, \theta_m^{(0)} \sim \mu_0$ to initialize a width-$m$ two-layer network in $1/m$ scaling, and evolve the parameters by online stochastic gradient descent with step size $s_k = \varepsilon \xi(k \varepsilon)$ ($0 < \varepsilon \le 1$, bounded Lipschitz schedule $\xi$) for $k = 0, \dots, \lfloor T / \varepsilon \rfloor$. Let $\hat{\mu}_k^{(m)} = \frac{1}{m} \sum_{j=1}^m \delta_{\theta_j^{(k)}}$ be the empirical parameter measure.

Then there exists a constant $C > 0$ (depending only on the regularity constants, not on $m, d, \varepsilon, T$) such that for any test function $f : \Theta \to \mathbb{R}$ satisfying $\|f\|_\infty \le 1$ and $\|f\|_{\mathrm{Lip}} \le 1$, and any $z > 0$, with probability at least $1 - e^{-z^2}$,

$$
\sup_{0 \le k \le T / \varepsilon} \left| \int_{\Theta} f \, d\hat{\mu}_k^{(m)} - \int_{\Theta} f \, d\mu_{k \varepsilon} \right| \le C e^{C T} \sqrt{\frac{1}{m} \vee \varepsilon} \left( \sqrt{d + \log\!\left(\frac{m}{\varepsilon}\right)} + z \right).
$$

In particular, as $m \to \infty$ and $\varepsilon \to 0$ with $(1/m \vee \varepsilon)(d + \log(m/\varepsilon)) \to 0$, the finite-width SGD trajectory concentrates uniformly on $[0, T]$ around the deterministic mean-field PDE.

## Depends on

- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Expansion

A complete expansion formalizes the Sznitman synchronous coupling of Mei, Montanari, and Nguyen (2018):

1. **Nonlinear McKean–Vlasov ideal particles.** Construct $m$ i.i.d. continuous-time particles $\bar{\theta}_j(t)$ driven by the exact mean-field drift $-\nabla_\theta \Psi(\bar{\theta}_j(t); \mu_t)$ from the same initialization $\theta_j^{(0)}$.
2. **Propagation of chaos for continuous gradient flow.** Bound $\max_j \|\theta_j(t) - \bar{\theta}_j(t)\|_2$ via Grönwall's inequality and concentration of empirical averages of $U(\theta, \bar{\theta}_j(t))$ around $\int U(\theta, \theta')\, d\mu_t(\theta')$.
3. **Time discretization and SGD martingale error.** Control the drift discretization error $O(\varepsilon)$ and the stochastic gradient martingale via Azuma–Hoeffding / sub-Gaussian concentration across $T / \varepsilon$ steps.

## Sources

- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proceedings of the National Academy of Sciences 115(33) (2018), E7665–E7671, Theorem 3 (Equations (18)–(19)). <https://doi.org/10.1073/pnas.1806579115>
