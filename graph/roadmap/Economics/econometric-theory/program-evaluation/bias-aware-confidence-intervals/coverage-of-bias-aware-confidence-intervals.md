# Coverage of bias-aware confidence intervals built on a normal estimator with bounded bias

Let $\mathcal F$ be a set of parameters with a real functional $L$, and for each $f \in \mathcal F$ let $P_f$ be a probability under which an estimator $\hat L$ is normal with mean $Lf + b_f$ and variance $s^2$, where $s > 0$ does not depend on $f$ and $\underline b \le b_f \le \overline b$ for all $f$, with finite $\underline b \le \overline b$. (In the [RD model](taylor-smoothness-class-and-linear-rd-estimators.md), a linear estimator with $\mathrm{sd}(\hat L) > 0$ and [finite worst-case bias](worst-case-bias-of-linear-rd-estimators.md) is such an estimator, with $s = \mathrm{sd}(\hat L)$, $\overline b = \overline{\mathrm{bias}}_{\mathcal F}(\hat L)$ and $\underline b = \underline{\mathrm{bias}}_{\mathcal F}(\hat L)$.) Let $\Phi$ be the standard normal distribution function, $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ for $\alpha \in (0, 1)$, and for $t \in \mathbb R$ let $\mathrm{cv}_\alpha(t)$ be the $1 - \alpha$ quantile of $|V|$ for $V \sim N(t, 1)$, the unique $c \ge 0$ with $\Phi(c - t) - \Phi(-c - t) = 1 - \alpha$.

**Theorem.** For every $f \in \mathcal F$,

1. $$
    P_f\bigl( Lf \ge \hat L - \overline b - s\, z_{1-\alpha} \bigr) \ge 1 - \alpha;
    $$

2. with $B = \max\{|\underline b|, |\overline b|\}$,

    $$
    P_f\bigl( |\hat L - Lf| \le s\, \mathrm{cv}_\alpha(B / s) \bigr) \ge 1 - \alpha.
    $$

So $[\hat L - \overline b - s z_{1-\alpha}, \infty)$ and $\hat L \pm s\, \mathrm{cv}_\alpha(B / s)$ are confidence intervals for $Lf$ with coverage at least $1 - \alpha$ uniformly over $\mathcal F$, whatever the bias $b_f$ within its bounds.

**Proof.** Put $V = (\hat L - Lf - b_f) / s$, which is standard normal under $P_f$.

(1.) The event is $V \le (\overline b - b_f)/s + z_{1-\alpha}$, which contains $\{V \le z_{1-\alpha}\}$ because $\overline b - b_f \ge 0$; its probability is therefore at least $\Phi(z_{1-\alpha}) = 1 - \alpha$.

(2.) For $c \ge 0$, let $\pi_c(t) = P(|V + t| \le c) = \Phi(c - t) - \Phi(-c - t)$, for $t \in \mathbb R$. By symmetry of the standard normal density $\phi$, $\pi_c(-t) = \pi_c(t)$. Moreover $\pi_c'(t) = \phi(c + t) - \phi(c - t) \le 0$ for $t \ge 0$, because $|c - t| \le c + t$ and $\phi(x)$ decreases in $|x|$. So $\pi_c(t)$ is nonincreasing in $|t|$. The function $c \mapsto \pi_c(t)$ is continuous and strictly increasing from $0$ to $1$, so $\mathrm{cv}_\alpha(t)$ is well defined. The event in 2 is $|V + b_f/s| \le \mathrm{cv}_\alpha(B/s)$, with $|b_f/s| \le B/s$, so its probability is $\pi_c(b_f/s) \ge \pi_c(B/s) = 1 - \alpha$ for $c = \mathrm{cv}_\alpha(B/s)$.

The source states both intervals, its (20) and (22) (and (12)–(13) for the RD model), as following from the normality of affine estimators with bias between $\underline{\mathrm{bias}}$ and $\overline{\mathrm{bias}}$; the proof above is written out here. The source's (20) and (22) also give the shortest such fixed-length interval and the worst-case quantile of excess length, which this page does not state.

## Depends on

- [Taylor smoothness classes and linear estimators in a regression-discontinuity model](taylor-smoothness-class-and-linear-rd-estimators.md)
- [Worst-case bias of a linear estimator over a Taylor class](worst-case-bias-of-linear-rd-estimators.md)

## Proof depends on

- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md): the function $\Phi$; its derivative is the standard normal density $\phi$, by the fundamental theorem of calculus.

## Sources

- T. B. Armstrong and M. Kolesár, "Optimal inference in a class of regression models", *Econometrica* 86(2):655–683, 2018, <https://doi.org/10.3982/ECTA14434>: Section 2.1 (the two-sided interval and Table I), Section 2.2 (equations (12)–(13)) and Section 3.2 (equations (20) and (22)).
