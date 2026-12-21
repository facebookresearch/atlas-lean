# Dismal theorem when the shock density is bounded away from zero near zero

*Model (Weitzman).* Future consumption is $C = e^Y$, present consumption is $1$, relative risk aversion is $\eta > 1$ and the time-preference factor is $\beta \in (0, 1]$. The growth rate is $Y = \mu + sZ$ with $\mu$ known and the scale $s > 0$ unknown. The shock $Z$ has a piecewise continuous density $\varphi$ with $\int z\varphi(z)\,dz = 0$ and $\int z^2\varphi(z)\,dz = 1$, $\varphi > 0$ on a neighbourhood of $0$, and $\mathbb{E}[e^{-\alpha Z}] < \infty$ for every $\alpha > 0$; given $s$, $Y$ has density $h(y \mid s) = \frac1s \varphi\big(\frac{y - \mu}{s}\big)$. The agent has observed data $y_1, \dots, y_n$ and holds the scale-invariant prior $s^{-k}$ on $(0, \infty)$, for some real $k$. The posterior density is

$$
p_n(s \mid y) = \frac{1}{N}\, s^{-k} \prod_{j=1}^n h(y_j \mid s), \qquad N = \int_0^\infty s^{-k} \prod_{j=1}^n h(y_j \mid s)\, ds,
$$

and the posterior-predictive density is $f(y) = \int_0^\infty h(y \mid s)\, p_n(s \mid y)\, ds$. For $\lambda > 0$ put $D(\lambda) = [1 + (\eta - 1)\lambda]^{-1/(\eta - 1)} \in (0, 1)$, and let

$$
\mathbb{E}[M \mid \lambda] = \int_{\ln D(\lambda)}^\infty \beta e^{-\eta y} f(y)\, dy + D(\lambda)^{-\eta} \int_{-\infty}^{\ln D(\lambda)} f(y)\, dy \in [0, \infty],
$$

the expected stochastic discount factor when it equals $\beta e^{-\eta Y}$ for $Y \ge \ln D(\lambda)$ and $D(\lambda)^{-\eta}$ for $Y < \ln D(\lambda)$.

**Theorem.** Assume, in addition, that the posterior is proper, $0 < N < \infty$, and that $\liminf_{z \to 0} \varphi(z) > 0$. Then

$$
\lim_{\lambda \to \infty} \mathbb{E}[M \mid \lambda] = +\infty.
$$

The source states this limit for every $n$ and $k$ under the model's hypotheses, which require only $\varphi > 0$ near $0$. This page adds the condition $\liminf_{z \to 0} \varphi(z) > 0$, for instance $\varphi$ continuous at $0$ with $\varphi(0) > 0$, as the normal density is, together with the properness of the posterior, and proves the limit under these hypotheses only; it makes no claim about the statement under the source's weaker hypotheses.

**Proof.** *Reduction.* Since $\eta > 1$, $D(\lambda)$ decreases to $0$ as $\lambda \to \infty$, so $\ln D(\lambda) \to -\infty$. For real $a$ put $g(a) = \int e^{-\eta y} \mathbf 1\{y \ge a\}\, f(y)\, dy$, which is nonincreasing in $a$. Both terms of $\mathbb{E}[M \mid \lambda]$ are nonnegative, so $\mathbb{E}[M \mid \lambda] \ge \beta\, g(\ln D(\lambda))$. The integrands $e^{-\eta y}\mathbf 1\{y \ge -m\} f(y)$ increase pointwise to $e^{-\eta y} f(y)$ as $m \to \infty$, so by the [monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) $g(-m) \to \int e^{-\eta y} f(y)\, dy$. If this integral is $+\infty$, then for every bound $K$ there is $m$ with $g(-m) > K$, and $\mathbb{E}[M \mid \lambda] \ge \beta g(-m) > \beta K$ as soon as $\ln D(\lambda) \le -m$; so it suffices to show $\int e^{-\eta y} f(y)\, dy = +\infty$.

*Tonelli.* The function $(s, y) \mapsto e^{-\eta y} h(y \mid s)\, s^{-k} \prod_j h(y_j \mid s)$ is nonnegative and Borel on $(0, \infty) \times \mathbb{R}$, because a piecewise continuous $\varphi$ is Borel. By [Tonelli's theorem](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) and the substitution $z = (y - \mu)/s$ in the inner integral,

$$
\int e^{-\eta y} f(y)\, dy = \frac1N \int_0^\infty s^{-k-n} \prod_{j=1}^n \varphi\Big(\frac{y_j - \mu}{s}\Big)\, e^{-\eta\mu}\, \mathbb{E}\big[e^{-\eta s Z}\big]\, ds.
$$

*Lower bound.* By the added hypothesis there are $c > 0$ and $\delta > 0$ with $\varphi(z) \ge c$ whenever $0 < |z| < \delta$. The model's condition $\varphi > 0$ on a neighbourhood of $0$ gives $\varphi(0) > 0$; put $c_0 = \min(c, \varphi(0)) > 0$. Let $A = \max_j |y_j - \mu|$; for $s > A/\delta$ every $(y_j - \mu)/s$ is either $0$ (when $y_j = \mu$) or of absolute value in $(0, \delta)$, so the product is at least $c_0^n$. Next, $P(Z < 0) > 0$: otherwise $Z \ge 0$ almost surely with mean $0$, so $Z = 0$ almost surely, contradicting variance $1$. Since $\{Z < 0\}$ is the increasing union of the events $\{Z \le -1/m\}$, there is $b > 0$ with $q = P(Z \le -b) > 0$, and then $\mathbb{E}[e^{-\eta s Z}] \ge q\, e^{\eta b s}$. Hence for $s > \max(A/\delta, 1)$ the integrand is at least $c_0^n q\, e^{-\eta\mu}\, s^{-k-n} e^{\eta b s}$. Since $s^{-k-n} e^{\eta b s} \to \infty$ as $s \to \infty$, it is at least $1$ for all large $s$, and its integral over $(\max(A/\delta, 1), \infty)$ is infinite. As $N < \infty$, $\int e^{-\eta y} f(y)\, dy = +\infty$, which completes the proof.

## Depends on

None.

## Proof depends on

- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- M. L. Weitzman, "On modeling and interpreting the economics of catastrophic climate change", *Review of Economics and Statistics* 91(1):1–19, 2009, <https://doi.org/10.1162/rest.91.1.1>; author's final version, labelled "REStat FINAL Version", July 7, 2008: Section 2, equations (3)–(4) and (7)–(11), with the conditions on the shock density stated on p. 13; Section 3, equations (14)–(16); Section 4, Theorem 1 with equations (17)–(20) and footnote 10, which describes the source's proof as a sketch.
