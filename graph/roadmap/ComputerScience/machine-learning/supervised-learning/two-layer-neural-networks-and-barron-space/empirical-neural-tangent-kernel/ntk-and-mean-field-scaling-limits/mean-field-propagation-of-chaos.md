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
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean-field representation of two-layer neural networks](mean-field-two-layer-network-representation.md)
- [Mean-field Wasserstein gradient-flow PDE for two-layer networks](mean-field-wasserstein-gradient-flow-pde.md)

## Expansion

2. **Propagation of chaos for continuous gradient flow.** Bound $\max_j \|\theta_j(t) - \bar{\theta}_j(t)\|_2$ via Grönwall's inequality and concentration of empirical averages of $U(\theta, \bar{\theta}_j(t))$ around $\int U(\theta, \theta')\, d\mu_t(\theta')$.

- Prove that the mean-field PDE $\partial_t\mu_t=2\xi(t)\nabla_\theta\cdot\big(\mu_t\nabla_\theta\Psi(\theta;\mu_t)\big)$, in the weak sense, has a unique solution $(\mu_t)_{t\ge0}$ from $\mu_0$, and that the nonlinear dynamics $\bar\theta_j(t)=\theta_j^{(0)}-2\int_0^t\xi(s)\nabla_\theta\Psi(\bar\theta_j(s);\mu_s)\,ds$, with $\mu_s$ the law of $\bar\theta_j(s)$ and $\Psi(\theta;\mu)=V(\theta)+\int U(\theta,\theta')\,\mu(d\theta')$, has a unique solution whose laws $(\mu_t)_{t\ge0}$ solve that PDE (used without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7, Remark 7.1 and equations (7.4)–(7.5), p. 23, citing A.-S. Sznitman, “Topics in propagation of chaos”, 1991, Theorem 1.1).
- Prove that $t\mapsto\bar\theta_j(t)$ is $K_1K_3$-Lipschitz and $t\mapsto\mu_t$ is $K_1K_3$-Lipschitz in the Wasserstein distance $W_2$ (Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7, Lemma 7.1, p. 23).
- Prove that the trajectories $\bar\theta_1,\dots,\bar\theta_m$ started from the independent initial neurons are independent and identically distributed, and that almost surely $\frac1m\sum_{j=1}^m\delta_{\bar\theta_j(t)}$ converges weakly to $\mu_t$ as $m\to\infty$ (stated without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7, equation (7.7), p. 23).
- Prove that $G(\theta;\mu)=-\nabla_\theta\Psi(\theta;\mu)$ satisfies $\|G(\theta;\mu)\|_2\le K$, $\|G(\theta_1;\mu)-G(\theta_2;\mu)\|_2\le K\|\theta_1-\theta_2\|_2$ and $\|G(\theta;\mu_1)-G(\theta;\mu_2)\|_2\le K\,d_{\mathrm{BL}}(\mu_1,\mu_2)$, with $d_{\mathrm{BL}}$ the bounded-Lipschitz distance and $K$ depending only on $K_3$ (stated without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, equations (7.9)–(7.10), p. 24).
- Prove that if $(X_k)_{k\ge0}$ is a martingale in $\mathbb R^d$ with respect to $(\mathcal F_k)_{k\ge0}$, $X_0=0$, and $\mathbb E[e^{\langle\lambda,X_k-X_{k-1}\rangle}\mid\mathcal F_{k-1}]\le e^{L^2\|\lambda\|_2^2/2}$ almost surely for all $k\ge1$ and $\lambda\in\mathbb R^d$, then $\mathbb P\big[\max_{k\le n}\|X_k\|_2\ge2L\sqrt n(\sqrt d+t)\big]\le e^{-t^2}$ for every $t\ge0$ (Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, Appendix A, Lemma A.1, pp. 102–103).
- Prove that if $X$ is a random vector with $\|X\|_{\psi_2}\le a$ and $Y$ is a random variable with $|Y|\le b$ almost surely, then $\|YX\|_{\psi_2}\le ab$ (used without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, proof of Lemma 7.2, pp. 25–26, citing S. Mei, Y. Bai and A. Montanari, “The landscape of empirical risk for non-convex losses”, 2016, Lemma 1(d)).
- Prove that $u(t)\le a\,e^{Kt}$ for every $t\in[0,T]$ when $u\ge0$ is integrable on $[0,T]$, $K\ge0$ and $u(t)\le a+K\int_0^tu(s)\,ds$ for every $t\in[0,T]$ ([Gronwall inequality in integral form](../../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)).
- Prove that there is a constant $K$ depending only on $K_1,K_2,K_3$ such that for every $T\ge0$ and $z>0$, with probability at least $1-e^{-z^2}$, $\max_{j\le m}\sup_{0\le k\le T/\varepsilon}\|\theta_j^{(k)}-\bar\theta_j(k\varepsilon)\|_2\le Ke^{KT}\sqrt{1/m\vee\varepsilon}\,\big(\sqrt{d+\log(m(T/\varepsilon\vee1))}+z\big)$ (Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, Lemma 7.2, pp. 24–27).
- Prove that $\max_{0\le k\le T/\varepsilon}|R_m(\bar\theta(k\varepsilon))-R_m(\theta^{(k)})|\le K\max_{j\le m}\max_{0\le k\le T/\varepsilon}\|\theta_j^{(k)}-\bar\theta_j(k\varepsilon)\|_2$, where $\bar\theta(t)=(\bar\theta_j(t))_{j\le m}$ (Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, Lemma 7.3, p. 27).
- Prove that with probability at least $1-e^{-z^2}$, $\max_{0\le k\le T/\varepsilon}|R_m(\bar\theta(k\varepsilon))-R(\mu_{k\varepsilon})|\le K\sqrt{1/m}\,\big(\sqrt{d+\log(m(T/\varepsilon\vee1))}+z\big)$ (Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, Lemma 7.4, p. 27).
- Prove that for every $f:\Theta\to\mathbb R$ with $\|f\|_\infty,\|f\|_{\mathrm{Lip}}\le1$, with probability at least $1-e^{-z^2}$, $\max_{0\le k\le T/\varepsilon}\big|\frac1m\sum_{j=1}^mf(\bar\theta_j(k\varepsilon))-\int_\Theta f\,d\mu_{k\varepsilon}\big|\le K\sqrt{1/m}\,\big(\sqrt{d+\log(m(T/\varepsilon\vee1))}+z\big)$ (stated without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, p. 27).
- Prove that if the bound of item 2 on $\big|\int_\Theta f\,d\hat\mu_k^{(m)}-\int_\Theta f\,d\mu_{k\varepsilon}\big|$ holds for every $T>0$, $z>0$ and $f$ with $\|f\|_\infty,\|f\|_{\mathrm{Lip}}\le1$, then $\hat\mu^{(m)}_{\lfloor t/\varepsilon_m\rfloor}$ converges weakly to $\mu_t$ almost surely for every fixed $t\ge0$ along every sequence $(m,\varepsilon_m)$ as in item 1 (stated without proof in Mei, Montanari and Nguyen, 2018, arXiv:1804.06561v2, §7.1, p. 27).

## Sources

- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proceedings of the National Academy of Sciences 115(33) (2018), E7665–E7671, Theorem 3 (Equations (18)–(19)). <https://doi.org/10.1073/pnas.1806579115>
- S. Mei, A. Montanari, and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, arXiv:1804.06561v2 (2018), Theorem 3, which states the almost-sure weak limit of item 1 for a fixed time $t$. <https://arxiv.org/abs/1804.06561v2>
- arXiv:1804.06561v2 (2018), read; published as S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, Proc. Natl. Acad. Sci. USA 115(33) (2018), E7665–E7671.
