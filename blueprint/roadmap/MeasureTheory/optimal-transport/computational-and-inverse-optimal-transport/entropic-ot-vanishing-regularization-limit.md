# Zero-regularization convergence of entropic optimal transport

As the regularization parameter $\varepsilon \to 0^+$, the optimal entropic transport cost $\mathrm{OT}_\varepsilon(\mu, \nu)$ converges to the unregularized Kantorovich cost $\mathrm{OT}_0(\mu, \nu)$, and the unique entropic plans $\pi_\varepsilon$ cluster narrowly at optimal unregularized plans, uniquely selecting the minimum-KL optimal plan whenever finite-entropy optimal plans exist.

**Theorem (Cominetti–San Martín, 1994; Léonard, 2012; Carlier–Duval–Peyré–Schmitzer, 2017).** Let $X$ and $Y$ be compact metric spaces (or finite sets), let $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, and let $c : X \times Y \to [0, \infty)$ be continuous. For each $\varepsilon > 0$, let $\pi_\varepsilon \in \Pi(\mu, \nu)$ be the unique minimizer of $\mathrm{OT}_\varepsilon(\mu, \nu)$.

1. **Cost convergence:** $\lim_{\varepsilon \to 0^+} \mathrm{OT}_\varepsilon(\mu, \nu) = \mathrm{OT}_0(\mu, \nu) := \min_{\pi \in \Pi(\mu, \nu)} \int c\, d\pi$.
2. **Plan convergence:** Every weak-$*$ (narrow) cluster point $\pi^*$ of $(\pi_\varepsilon)_{\varepsilon \to 0^+}$ belongs to the set $\Pi^*(\mu, \nu)$ of unregularized optimal transport plans for $c$.
3. **Maximum-entropy selection (finite / finite-entropy case):** If $\Pi^*(\mu, \nu)$ contains at least one plan with $D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu) < \infty$ (in particular, whenever $X$ and $Y$ are finite), then the entire family $\pi_\varepsilon$ converges as $\varepsilon \to 0^+$ to the **unique** optimal plan $\pi^*_0 \in \Pi^*(\mu, \nu)$ minimizing $D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu)$ over $\Pi^*(\mu, \nu)$, and for finite spaces $\mathrm{OT}_\varepsilon(\mu, \nu) - \mathrm{OT}_0(\mu, \nu) = O(\varepsilon \log(|X||Y|))$.

**Proof sketch.** On compact $X \times Y$, $\Pi(\mu, \nu)$ is narrowly compact. For any $\pi \in \Pi^*(\mu, \nu)$ with $D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu) < \infty$, optimality of $\pi_\varepsilon$ gives $\mathrm{OT}_0 \le \int c\, d\pi_\varepsilon \le \mathrm{OT}_\varepsilon \le \mathrm{OT}_0 + \varepsilon D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu)$, yielding (1) and $D_{\mathrm{KL}}(\pi_\varepsilon \,\|\, \mu \otimes \nu) \le D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu)$; passing to a cluster point $\pi^*$ via lower semicontinuity of $D_{\mathrm{KL}}$ gives $D_{\mathrm{KL}}(\pi^* \,\|\, \mu \otimes \nu) \le D_{\mathrm{KL}}(\pi \,\|\, \mu \otimes \nu)$, uniquely selecting $\pi^*_0$ by strict convexity of $D_{\mathrm{KL}}$. For general compact spaces where optimal plans may be singular, block-approximation of any $\pi \in \Pi^*(\mu, \nu)$ by smooth finite-entropy couplings establishes $\Gamma$-convergence and (1)–(2) (Carlier–Duval–Peyré–Schmitzer, 2017).

## Depends on

- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)
- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)
- [Existence of an optimal transport plan](../monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Proof depends on

- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)
- [Existence of an optimal transport plan](../monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)
- [Relative entropy / Kullback–Leibler divergence](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Sources

- R. Cominetti and J. San Martín, [*Asymptotic analysis of the exponential penalty trajectory in linear programming*](https://doi.org/10.1007/BF01582220), Math. Program. 67 (1994), 169–187.
- C. Léonard, [*From the Schrödinger problem to the Monge–Kantorovich problem*](https://doi.org/10.1016/j.jfa.2011.11.026), J. Funct. Anal. 262(4) (2012), 1879–1920: Section 2.
- G. Carlier, V. Duval, G. Peyré, and B. Schmitzer, [*Convergence of entropic schemes for optimal transport and gradient flows*](https://doi.org/10.1137/15M1050264), SIAM J. Math. Anal. 49(2) (2017), 1385–1418: Section 2.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.1, Proposition 4.1.
