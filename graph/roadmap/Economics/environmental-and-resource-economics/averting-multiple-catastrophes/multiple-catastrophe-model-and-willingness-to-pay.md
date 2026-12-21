# Multiple-catastrophe consumption model and willingness to pay

Fix a growth rate $g$, a rate of time preference $\delta$ and a coefficient of relative risk aversion $\eta > 1$. There are $N$ types of catastrophe. Type $i$ arrives as a [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) $Q_i(t)$ of rate $\lambda_i \ge 0$, and its $n$-th arrival lowers log consumption permanently by a random amount $\varphi_{i,n} \ge 0$ (the source defines a catastrophe as an event that reduces log consumption), the $\varphi_{i,n}$ being identically distributed in $n$. For every $t \ge 0$ the random variables $Q_1(t), \dots, Q_N(t)$ and $\varphi_{i,n}$ ($1 \le i \le N$, $n \ge 1$) are [independent](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md); this independence is used in computing the cumulant-generating function. Log consumption, normalized by $C_0 = 1$, is

$$
c_t = \log C_t = g t - \sum_{i=1}^{N} \sum_{n=1}^{Q_i(t)} \varphi_{i,n}.
$$

For real $\theta$ put

$$
\kappa(\theta) = g\theta + \sum_{i=1}^{N} \lambda_i \left( \mathbb{E}\, e^{-\theta \varphi_{i,1}} - 1 \right) \in (-\infty, +\infty],
$$

where $\mathbb{E}\, e^{-\theta\varphi_{i,1}} \in (0, \infty]$ and a term with $\lambda_i = 0$ is $0$. For a set $S \subseteq \{1, \dots, N\}$ of types, $\kappa^{(S)}$ denotes $\kappa$ with $\lambda_i = 0$ for every $i \in S$ (the catastrophes in $S$ eliminated), and $\kappa^{(i)} = \kappa^{(\{i\})}$.

*Moments.* For all real $\theta$ and $t \ge 0$, $\mathbb{E}\, C_t^\theta = e^{t\kappa(\theta)}$ in $[0, \infty]$, with $0 \cdot (+\infty) = 0$ at $t = 0$. Indeed, write $Y_{i,n} = e^{-\theta\varphi_{i,n}} > 0$. Then

$$
C_t^\theta = e^{g\theta t} \sum_{m \in \mathbb{N}^N} \prod_{i=1}^N \Big( \mathbf 1\{Q_i(t) = m_i\} \prod_{n=1}^{m_i} Y_{i,n} \Big),
$$

a sum of nonnegative terms, so [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) for $P$ and counting measure on $\mathbb{N}^N$ lets the expectation pass inside the sum. Each term involves the finite family $Q_1(t), \dots, Q_N(t)$ and $Y_{i,n}$, $n \le m_i$. That family is independent, so its [joint law is the product of the individual laws](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md), and Tonelli's theorem for that product gives the expectation of the term as $\prod_i P(Q_i(t) = m_i)\,(\mathbb{E}\, Y_{i,1})^{m_i}$. Since $Q_i(0) = 0$ almost surely, $Q_i(t)$ has the Poisson law of mean $\lambda_i t$, and summing over $m$ gives

$$
\mathbb{E}\, C_t^\theta = e^{g\theta t} \prod_{i=1}^N \sum_{m_i \ge 0} e^{-\lambda_i t} \frac{(\lambda_i t)^{m_i}}{m_i!} (\mathbb{E}\, Y_{i,1})^{m_i} = e^{g\theta t} \prod_{i=1}^N e^{\lambda_i t(\mathbb{E}\, Y_{i,1} - 1)} = e^{t\kappa(\theta)},
$$

with both sides $+\infty$ when some $\lambda_i t > 0$ has $\mathbb{E}\, Y_{i,1} = \infty$.

*Welfare.* Welfare is $\mathbb{E} \int_0^\infty e^{-\delta t} C_t^{1-\eta}/(1-\eta)\, dt$. Each path of $Q_i$ is almost surely nondecreasing, so the set $\{(\omega, t) : Q_i(t)(\omega) \ge k\}$ differs from the measurable set $\{t > \tau_k(\omega)\}$, where $\tau_k = \inf\{q \in \mathbb{Q} : Q_i(q) \ge k\}$, only on a set whose $\omega$-sections are single points or empty; hence $(\omega, t) \mapsto e^{-\delta t} C_t(\omega)^{1-\eta} \ge 0$ is almost everywhere measurable for $P \times$ Lebesgue measure. By Tonelli's theorem and the moment formula at $\theta = 1 - \eta$,

$$
\mathbb{E} \int_0^\infty e^{-\delta t} C_t^{1-\eta}\, dt = \int_0^\infty e^{(\kappa(1-\eta) - \delta)t}\, dt,
$$

which is $1/(\delta - \kappa(1-\eta))$ if $\delta - \kappa(1-\eta) > 0$ and $+\infty$ otherwise. So welfare equals $\dfrac{1}{(1-\eta)(\delta - \kappa(1-\eta))}$ and is finite exactly when $\delta - \kappa(1-\eta) > 0$, which is assumed; this already gives $\mathbb{E}\, e^{(\eta - 1)\varphi_{i,1}} < \infty$ for every type with $\lambda_i > 0$. Eliminating the types in $S$ replaces $\kappa$ by $\kappa^{(S)}$, and multiplying consumption permanently by a constant $a > 0$ multiplies welfare by $a^{1-\eta}$. Since $\varphi_{i,1} \ge 0$ and $\eta > 1$, $\mathbb{E}\, e^{(\eta-1)\varphi_{i,1}} \ge 1$, so $\delta - \kappa^{(S)}(1-\eta) \ge \delta - \kappa(1-\eta) > 0$: welfare stays finite after eliminating any set of types, and the right side of the equation below is at least $1$, so $w_S \in [0, 1)$.

The *willingness to pay* $w_S \in [0,1)$ to eliminate the types in $S$ is the permanent fraction of consumption whose sacrifice, combined with eliminating them, leaves welfare unchanged. By the welfare formula it is determined by

$$
(1 - w_S)^{1-\eta} = \frac{\delta - \kappa^{(S)}(1-\eta)}{\delta - \kappa(1-\eta)},
$$

and $w_i = w_{\{i\}}$. The *cost* of eliminating type $i$ is a permanent consumption tax $\tau_i \in [0,1)$; eliminating all types in $S$ multiplies consumption by $\prod_{i \in S} (1 - \tau_i)$ forever. The utility-based benefit and cost of type $i$ are

$$
B_i = (1 - w_i)^{1-\eta} - 1, \qquad K_i = (1 - \tau_i)^{1-\eta} - 1.
$$

Since $1 - \eta < 0$, the map $u \mapsto (1 - u)^{1-\eta}$ is increasing on $[0, 1)$ and equals $1$ at $u = 0$; hence $B_i$ and $K_i$ are nonnegative and increasing in $w_i$ and $\tau_i$, and $K_i > B_i$ exactly when $\tau_i > w_i$.

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section II (consumption process (5), cumulant-generating function (6), welfare (7) and its finiteness condition, standing assumption $\eta > 1$), Appendix A (computation of (6)) and Section III (process (9), CGF (10), willingness to pay (11), costs as permanent consumption taxes and definitions (15)).
