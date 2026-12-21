# With logarithmic utility, catastrophes can be averted one at a time

Consider the catastrophe process of the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md): log consumption $c_t = gt - \sum_{i=1}^N \sum_{n=1}^{Q_i(t)} \varphi_{i,n}$ with Poisson counts $Q_i$ of rates $\lambda_i \ge 0$, jumps $\varphi_{i,n} \ge 0$ identically distributed in $n$, and, for every $t$, the counts $Q_1(t), \dots, Q_N(t)$ and all jumps independent. Replace the CRRA utility of that page by logarithmic utility: welfare is $\mathbb{E}\int_0^\infty e^{-\delta t} \log C_t\, dt$ with $\delta > 0$. Assume $m_i = \mathbb{E}\,\varphi_{i,1} < \infty$ for every type with $\lambda_i > 0$, and put $\mu = \sum_i \lambda_i m_i$ and, for a set $S$ of types, $\mu^{(S)} = \sum_{i \notin S} \lambda_i m_i$, where a term with $\lambda_i = 0$ is $0$ (such a type never arrives).

As on the model page, the willingness to pay $w_S \in [0, 1)$ to eliminate the types in $S$ is the permanent fraction of consumption whose sacrifice, combined with eliminating them, leaves welfare unchanged, and $w_i = w_{\{i\}}$; eliminating the types in $S$ at permanent consumption taxes $\tau_i \in [0, 1)$ multiplies consumption by $\prod_{i \in S}(1 - \tau_i)$.

**Theorem.**

1. Welfare is finite and equals $(g - \mu)/\delta^2$.
2. $\log(1 - w_S) = -\frac1\delta \sum_{i \in S} \lambda_i m_i$ $= \sum_{i \in S} \log(1 - w_i)$.

3. Welfare after eliminating the types in $S$ at the taxes $\tau_i$ equals

    $$
    \dfrac{g - \mu}{\delta^2} + \dfrac1\delta \sum_{i \in S} \log\dfrac{1 - \tau_i}{1 - w_i}.
    $$

    Hence a set $S$ maximizes it exactly when it contains every type with $w_i > \tau_i$ and no type with $w_i < \tau_i$: catastrophes can be evaluated separately.

**Proof.** *Mean of the losses.* Let $J_t = \sum_i \sum_{n \le Q_i(t)} \varphi_{i,n} \ge 0$, so that $\log C_t = gt - J_t$. For one type,

$$
\sum_{n \le Q_i(t)} \varphi_{i,n} = \sum_{k \ge 0} \sum_{n \le k} \mathbf 1\{Q_i(t) = k\}\, \varphi_{i,n},
$$

a sum of nonnegative terms, so by [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) its expectation is the sum of the expectations. Each term involves two independent random variables, $Q_i(t)$ and $\varphi_{i,n}$; their [joint law is the product of their laws](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md), so Tonelli's theorem on that product gives

$$
\mathbb{E}[\mathbf 1\{Q_i(t) = k\}\varphi_{i,n}] = P(Q_i(t) = k)\, m_i.
$$

Since $Q_i(0) = 0$ almost surely, $Q_i(t)$ has the Poisson law of mean $\lambda_i t$, and

$$
\sum_k k\, e^{-\lambda_i t}(\lambda_i t)^k/k! = \lambda_i t\, e^{-\lambda_i t}\sum_{k \ge 1} (\lambda_i t)^{k-1}/(k-1)! = \lambda_i t
$$

by the [power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md). Hence $\mathbb{E} J_t = \mu t$.

*Welfare.* The map $(\omega, t) \mapsto e^{-\delta t} J_t(\omega) \ge 0$ is almost everywhere measurable for the product of $P$ and Lebesgue measure, as on the model page, so by Tonelli's theorem

$$
\mathbb{E}\int_0^\infty e^{-\delta t} J_t\, dt = \int_0^\infty e^{-\delta t}\mu t\, dt = \mu/\delta^2 < \infty.
$$

Since also $\int_0^\infty e^{-\delta t} g t\, dt = g/\delta^2$ is finite, $\int_0^\infty e^{-\delta t}\log C_t\, dt$ is integrable and its expectation is $(g - \mu)/\delta^2$, which is part 1.

*Willingness to pay and taxes.* Eliminating the types in $S$ replaces $\mu$ by $\mu^{(S)}$, and multiplying consumption permanently by $a > 0$ adds $\int_0^\infty e^{-\delta t}\log a\, dt = (\log a)/\delta$ to welfare. So $w_S$ is determined by

$$
(g - \mu)/\delta^2 = (\log(1 - w_S))/\delta + (g - \mu^{(S)})/\delta^2,
$$

that is,

$$
\log(1 - w_S) = (\mu^{(S)} - \mu)/\delta = -\frac1\delta\sum_{i \in S}\lambda_i m_i;
$$

this lies in $(-\infty, 0]$, so $w_S \in [0, 1)$, and taking $S = \{i\}$ gives part 2. Welfare after eliminating $S$ at the taxes is $(g - \mu^{(S)})/\delta^2 + \frac1\delta\sum_{i \in S}\log(1 - \tau_i)$; substituting

$$
(g - \mu^{(S)})/\delta^2 = (g - \mu)/\delta^2 - \frac1\delta\sum_{i \in S}\log(1 - w_i)
$$

gives part 3, a sum of separate terms that are positive exactly when $w_i > \tau_i$.

Under constant relative risk aversion $\eta > 1$ the corresponding problem is [not separable](which-catastrophes-to-avert.md).

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online): Result 5 (Section III.C) and its proof in Appendix B, equations (27)–(28). The source expresses welfare as $\kappa'(0)/\delta^2$ using $\kappa_t'(0) = \mathbb{E}\log C_t$; the proof above computes $\mathbb{E}\log C_t = (g - \mu)t$ directly, under the assumption $\mathbb{E}\,\varphi_{i,1} < \infty$ made on this page.
