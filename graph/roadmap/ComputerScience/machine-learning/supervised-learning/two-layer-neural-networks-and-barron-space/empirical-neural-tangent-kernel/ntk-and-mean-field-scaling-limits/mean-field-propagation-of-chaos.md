# Propagation of chaos for mean-field SGD on two-layer networks

On any fixed horizon $[0, T]$, the empirical parameter measure of width-$m$ online SGD with step size $\varepsilon \le 1$ concentrates around the deterministic mean-field PDE solution at rate $C e^{CT} \sqrt{1/m \vee \varepsilon} \sqrt{d + \log(m/\varepsilon)}$.

Assume, with constants $K_1, K_2, K_3$: the step-size schedule $\xi : [0, \infty) \to [0, \infty)$ is bounded and Lipschitz, $\|\xi\|_\infty, \|\xi\|_{\mathrm{Lip}} \le K_1$, with $\int_0^\infty \xi(t)\, dt = \infty$; the activation $\sigma_*(x; \theta)$ is bounded, $\|\sigma_*\|_\infty \le K_2$, with sub-Gaussian gradient $\|\nabla_\theta \sigma_*(x; \theta)\|_{\psi_2} \le K_2$, and the labels are bounded, $|y| \le K_2$; and $\nabla V$ and $\nabla_1 U$ are bounded by $K_3$ and $K_3$-Lipschitz. Let $\mu_0 \in \mathcal{P}(\Theta)$, $\Theta = \mathbb{R}^d$, and let $(\mu_t)_{t \ge 0}$ be the solution of the mean-field PDE from $\mu_0$.

Draw i.i.d. initial neurons $\theta_1^{(0)}, \dots, \theta_m^{(0)} \sim \mu_0$ for a width-$m$ two-layer network in $1/m$ scaling, and run online stochastic gradient descent with step size $s_k = \varepsilon \xi(k \varepsilon)$. Let $\hat{\mu}_k^{(m)} = \frac{1}{m} \sum_{j=1}^m \delta_{\theta_j^{(k)}}$ be the empirical parameter measure and $R_m(\theta^{(k)})$ the population risk of the width-$m$ network. Then:

1. for every fixed $t \ge 0$, $\hat{\mu}^{(m)}_{\lfloor t / \varepsilon \rfloor}$ converges weakly to $\mu_t$ almost surely along any sequence $(m, \varepsilon = \varepsilon_m)$ with $m \to \infty$, $\varepsilon_m \to 0$, $m / \log(m/\varepsilon_m) \to \infty$ and $\varepsilon_m \log(m / \varepsilon_m) \to 0$;
2. there is a constant $C$, depending only on $K_1, K_2, K_3$, such that for every $T > 0$, $z > 0$, $\varepsilon \le 1$ and every $f : \Theta \to \mathbb{R}$ with $\|f\|_\infty, \|f\|_{\mathrm{Lip}} \le 1$, with probability at least $1 - e^{-z^2}$,

$$
\sup_{0 \le k \le T / \varepsilon} \left| \int_{\Theta} f \, d\hat{\mu}_k^{(m)} - \int_{\Theta} f \, d\mu_{k \varepsilon} \right| \le C e^{C T} \operatorname{err}_{m,d}(z), \qquad \sup_{0 \le k \le T / \varepsilon} \bigl| R_m(\theta^{(k)}) - R(\mu_{k \varepsilon}) \bigr| \le C e^{C T} \operatorname{err}_{m,d}(z),
$$

where $\operatorname{err}_{m,d}(z) = \sqrt{1/m \vee \varepsilon}\, \bigl(\sqrt{d + \log(m/\varepsilon)} + z\bigr)$.

## Depends on

- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Empirical law of the first n terms of a sequence](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law.md)
- [Mean Field Risk](mean-field-risk.md)
- [Mean Field Potential](mean-field-potential.md)
- [Mean Field Interaction](mean-field-interaction.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)
- [Empirical law as an average of point masses](../../../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/empirical-law-eq.md)
- [Mean Field Network empirical Law](mean-field-network-empirical-law.md)
- [Mean-field risk of two-layer networks](mean-field-representation.md)

## Expansion

A complete expansion formalizes the Sznitman synchronous coupling of Mei, Montanari, and Nguyen (2018):

1. **Nonlinear McKean–Vlasov ideal particles.** Construct $m$ i.i.d. continuous-time particles $\bar{\theta}_j(t)$ driven by the exact mean-field drift $-\nabla_\theta \Psi(\bar{\theta}_j(t); \mu_t)$ from the same initialization $\theta_j^{(0)}$.
2. **Propagation of chaos for continuous gradient flow.** Bound $\max_j \|\theta_j(t) - \bar{\theta}_j(t)\|_2$ via Grönwall's inequality and concentration of empirical averages of $U(\theta, \bar{\theta}_j(t))$ around $\int U(\theta, \theta')\, d\mu_t(\theta')$.
3. **Time discretization and SGD martingale error.** Control the drift discretization error $O(\varepsilon)$ and the stochastic gradient martingale via Azuma–Hoeffding / sub-Gaussian concentration across $T / \varepsilon$ steps.

## Sources

- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proceedings of the National Academy of Sciences 115(33) (2018), E7665–E7671, Theorem 3 (Equations (18)–(19)). <https://doi.org/10.1073/pnas.1806579115>
- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, arXiv:1804.06561v2 (2018), Theorem 3, which states the almost-sure weak limit of item 1 for a fixed time $t$. <https://arxiv.org/abs/1804.06561v2>
