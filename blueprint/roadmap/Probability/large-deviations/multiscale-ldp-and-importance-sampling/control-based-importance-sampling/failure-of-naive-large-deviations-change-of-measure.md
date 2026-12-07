# Failure of naive static large-deviations importance sampling (Glasserman–Wang counterexample)

Tilting a rare-event simulation using a static change of measure matched to a single dominating large-deviation point can cause exponential variance blow-up, performing strictly worse than crude Monte Carlo.

Let $a > 0$, let $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ under $\mathbb{P}$, let $S_n := \frac{1}{n}\sum_{i=1}^n X_i \sim \mathcal{N}(0, 1/n)$, and consider the symmetric two-sided rare event $A := \{|S_n| \ge a\}$, whose probability satisfies $-\frac{1}{n}\log \mathbb{P}(S_n \in A) \to \gamma = \frac{a^2}{2}$.

**Lemma (Glasserman–Wang variance blow-up under static tilting).** Consider the static exponential tilt $\bar{\mathbb{P}}$ shifting the step mean to $+a$ (matching the upper dominating point $x^* = +a$, so $X_i \sim \mathcal{N}(a, 1)$ under $\bar{\mathbb{P}}$ and $\frac{d\mathbb{P}}{d\bar{\mathbb{P}}} = \exp(-n a S_n + \frac{n}{2} a^2)$), with unbiased estimator $\hat{p}_n := \mathbf{1}_{\{|S_n| \ge a\}} \frac{d\mathbb{P}}{d\bar{\mathbb{P}}}$. Then the second moment $\bar{\mathbb{E}}[\hat{p}_n^2] = \mathbb{E}_{\mathbb{P}}\bigl[\mathbf{1}_{\{|S_n| \ge a\}} \exp(-n a S_n + \frac{n}{2} a^2)\bigr]$ satisfies

$$
\lim_{n \to \infty} \left(-\frac{1}{n} \log \bar{\mathbb{E}}[\hat{p}_n^2]\right) = \inf_{|x| \ge a} \left(\frac{x^2}{2} + a x - \frac{a^2}{2}\right) = \inf_{|x| \ge a} \left(\frac{(x - a)^2}{2} + 2 a x - a^2\right) = -a^2 < 0,
$$

attained at the opposite tail $x = -a$, where the likelihood ratio $\frac{d\mathbb{P}}{d\bar{\mathbb{P}}}$ grows exponentially as $e^{\frac{3}{2} n a^2}$. Hence $\bar{\mathbb{E}}[\hat{p}_n^2] \asymp e^{+n a^2} \to +\infty$ exponentially fast, whereas even crude Monte Carlo has decay rate $+\frac{a^2}{2} > 0$.

By contrast, embedding the partial sums into $[0, 1]$ at noise scale $\varepsilon = 1/n$ and using the affine classical HJB solutions $U_\pm(t, x) := a(a \mp x) - \frac{1}{2}(1 - t) a^2$ (which satisfy $U_\pm(0, 0) = \frac{1}{2} a^2 = \gamma$ and $\min(U_+, U_-)(1, x) \le 0$ for $|x| \ge a$) in the mollified subsolution $\bar{U}_\delta(t, x) := -\delta \log\bigl(e^{-U_+(t, x)/\delta} + e^{-U_-(t, x)/\delta}\bigr)$ yields decay rate at least $2\gamma - \delta \log 2$, achieving asymptotic optimality ($2\gamma = a^2$) whenever $\delta = \delta(n) \downarrow 0$ with $n \delta(n) \to \infty$.

## Depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Proof depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Sources

- P. Glasserman and Y. Wang, *Counterexamples in importance sampling for large deviations probabilities*, Ann. Appl. Probab. 7 (1997), 731–746, Section 2, [Project Euclid](https://doi.org/10.1214/aoap/1034801251).
- P. Dupuis and H. Wang, *Importance sampling, large deviations, and differential games*, Stoch. Stoch. Rep. 76 (2004), 481–508, Section 2.1, [Taylor & Francis](https://doi.org/10.1080/10451120410001733845).
