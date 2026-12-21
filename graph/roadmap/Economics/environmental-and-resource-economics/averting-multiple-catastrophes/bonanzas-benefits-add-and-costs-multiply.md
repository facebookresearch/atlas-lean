# Bonanzas: benefits add and costs multiply for projects with good outcomes

Fix a growth rate $g$, a rate of time preference $\delta$ and a coefficient of relative risk aversion $\eta > 1$ with $\delta + g(\eta - 1) > 0$. There are $m$ projects. If project $j$ is implemented, then at the arrival times of a [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) $Q_j(t)$ of rate $\lambda_j \ge 0$, log consumption rises permanently by random amounts $\varphi_{j,i} \ge 0$, identically distributed in $i$. For every $t \ge 0$, the random variables $Q_1(t), \dots, Q_m(t)$ and $\varphi_{j,i}$ ($1 \le j \le m$, $i \ge 1$) are independent. If the set $S \subseteq \{1, \dots, m\}$ of projects is implemented, log consumption is

$$
c_t = \log C_t = gt + \sum_{j \in S} \sum_{i=1}^{Q_j(t)} \varphi_{j,i}.
$$

For real $\theta$ put

$$
\kappa^{(S)}(\theta) = g\theta + \sum_{j \in S} \lambda_j \big( \mathbb{E}\, e^{\theta\varphi_{j,1}} - 1 \big) \in (-\infty, +\infty],
$$

with $\kappa = \kappa^{(\varnothing)}$, $\kappa(\theta) = g\theta$, and $\kappa^{(j)} = \kappa^{(\{j\})}$. A term with $\lambda_j = 0$ is $0$. Welfare is $\mathbb{E}\int_0^\infty e^{-\delta t} C_t^{1-\eta}/(1-\eta)\, dt$.

Implementing project $j$ costs a permanent fraction $\tau_j \in [0, 1)$ of consumption. The *willingness to pay* $w_S$ for $S$ is the permanent fraction of consumption whose sacrifice, together with implementing $S$, leaves welfare at its level with no projects. Put $B_j = (1 - w_j)^{1-\eta} - 1$, $K_j = (1 - \tau_j)^{1-\eta} - 1$ and $D = \delta + g(\eta - 1) = \delta - \kappa(1 - \eta) > 0$.

**Theorem.**

1. For every $S$, welfare with $S$ implemented is finite and equals $1/\big((1-\eta)(\delta - \kappa^{(S)}(1-\eta))\big)$, with $\delta - \kappa^{(S)}(1-\eta) \ge D$. The willingness to pay $w_S \in [0, 1)$ is determined by

    $$
    (1 - w_S)^{1-\eta} = \frac{\delta - \kappa^{(S)}(1-\eta)}{\delta - \kappa(1-\eta)} .
    $$

2. Benefits add: $(1 - w_S)^{1-\eta} - 1 = \sum_{j \in S} B_j$.
3. Costs multiply: welfare with $S$ implemented and the costs $\tau_j$, $j \in S$, paid is

    $$
    \frac{\prod_{j \in S}(1 + K_j)}{(1 - \eta)\, D\, \big(1 + \sum_{j \in S} B_j\big)},
    $$

    so a set $S$ maximizes it if and only if it maximizes $V(S) = (1 + \sum_{j \in S} B_j)/\prod_{j \in S}(1 + K_j)$, with $V(\varnothing) = 1$.

**Proof.** *Moments.* Fix $S$, real $\theta$ and $t \ge 0$, and write $Y_{j,i} = e^{\theta\varphi_{j,i}} > 0$. Then

$$
C_t^\theta = e^{g\theta t} \sum_{n \in \mathbb{N}^S} \prod_{j \in S} \Big( \mathbf 1\{Q_j(t) = n_j\} \prod_{i=1}^{n_j} Y_{j,i} \Big),
$$

a sum of nonnegative terms. By [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) for $P$ and counting measure on $\mathbb{N}^S$, the expectation passes inside the sum. Each term involves the finite independent family $Q_j(t)$, $j \in S$, and $Y_{j,i}$, $i \le n_j$. Its [joint law is the product of the individual laws](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md), so Tonelli's theorem for that product gives the term's expectation as $\prod_{j} P(Q_j(t) = n_j)\, (\mathbb{E}\, Y_{j,1})^{n_j}$. Since $Q_j(0) = 0$ almost surely and $Q_j(t)$ is Poisson of mean $\lambda_j t$, the [power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md) gives

$$
\mathbb{E}\, C_t^\theta = e^{g\theta t} \prod_{j \in S} \sum_{n_j \ge 0} e^{-\lambda_j t}\frac{(\lambda_j t \,\mathbb{E}\, Y_{j,1})^{n_j}}{n_j!} = e^{t\kappa^{(S)}(\theta)} \quad \text{in } [0, \infty],
$$

with both sides $+\infty$ when some $\lambda_j t > 0$ has $\mathbb{E}\, Y_{j,1} = \infty$.

*Part 1.* At $\theta = 1 - \eta < 0$, $0 < \mathbb{E}\, e^{(1-\eta)\varphi_{j,1}} \le 1$ because $\varphi_{j,1} \ge 0$. So

$$
\delta - \kappa^{(S)}(1-\eta) = D + \sum_{j \in S}\lambda_j\big(1 - \mathbb{E}\, e^{(1-\eta)\varphi_{j,1}}\big) \ge D > 0
$$

is finite. Each path of $Q_j$ is almost surely nondecreasing. So $\{(\omega, t) : Q_j(t)(\omega) \ge k\}$ differs from the measurable set $\{t > \tau_k(\omega)\}$, where $\tau_k = \inf\{q \in \mathbb{Q} : Q_j(q) \ge k\}$, only on a set whose $\omega$-sections have at most one point. Hence $(\omega, t) \mapsto e^{-\delta t}C_t(\omega)^{1-\eta} \ge 0$ is almost everywhere measurable for $P \times$ Lebesgue measure. Tonelli's theorem and the moment formula give

$$
\mathbb{E}\int_0^\infty e^{-\delta t}C_t^{1-\eta}\, dt = \int_0^\infty e^{(\kappa^{(S)}(1-\eta) - \delta)t}\, dt = 1/(\delta - \kappa^{(S)}(1-\eta)),
$$

which gives the welfare formula. Sacrificing the fraction $w$ multiplies $C_t^{1-\eta}$ by $(1 - w)^{1-\eta}$. Equating with welfare at $S = \varnothing$ gives the displayed equation, whose right side is at least $1$; since $\eta > 1$, it has a unique solution $w_S \in [0, 1)$.

*Part 2.* Each project contributes its own term, so

$$
\sum_{j \in S}\kappa^{(j)}(\theta) = (|S| - 1)\kappa(\theta) + \kappa^{(S)}(\theta),
$$

an identity of finite numbers at $\theta = 1 - \eta$. Subtracting from $|S|\delta$, dividing by $D$ and using part 1 gives $\sum_{j \in S}(1 - w_j)^{1-\eta} = (|S| - 1) + (1 - w_S)^{1-\eta}$, which is the claim.

*Part 3.* Paying the costs multiplies consumption permanently by $\prod_{j \in S}(1 - \tau_j)$, and hence multiplies welfare by $\prod_{j \in S}(1 - \tau_j)^{1-\eta} = \prod_{j \in S}(1 + K_j)$. By parts 1 and 2,

$$
\delta - \kappa^{(S)}(1-\eta) = D(1 - w_S)^{1-\eta} = D(1 + \sum_{j \in S}B_j),
$$

which gives the formula. Since $(1 - \eta)D < 0$, welfare is largest exactly when the positive number $V(S)$ is largest.

These are the bonanza counterparts of [the additivity of utility-based benefits](benefits-of-averting-catastrophes-add.md) and of [which catastrophes to avert](which-catastrophes-to-avert.md). The CGF is evaluated at $1 - \eta < 0$ on nonnegative gains, so it is always finite, and no integrability condition on the gains is needed.

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Joint distribution of independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Power series of the real exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.C (Bonanzas): the process with projects $j = 1, \dots, m$, the CGFs $\kappa(\theta) = g\theta$, $\kappa^{(j)}$ and $\kappa^{(S)}$, expected utility with and without projects, the willingness to pay for a set of projects, the key formula

    $$
    \sum_{i \in S}\kappa^{(i)}(\theta) = (|S| - 1)\kappa(\theta) + \kappa^{(S)}(\theta),
    $$

    and the statement that Results 1 and 2 hold for bonanzas (accepted manuscript, PDF pages 29–30, printed pages 27–28). Here the finiteness condition $\delta + g(\eta - 1) > 0$ and the project costs $\tau_j$, which enter through Results 1 and 2, are stated explicitly.
