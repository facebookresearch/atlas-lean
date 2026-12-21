# High-probability weak regret of Exp3.P

Let $K \ge 2$ be a number of arms, $T \ge 1$ a horizon and $x = (x_i(t)) \in [0, 1]^{T \times K}$ the reward table of a
$K$-armed [oblivious adversarial bandit](../oblivious-adversarial-bandits.md): $x_i(t)$ is the reward of arm $i$ in
round $t$. Let

$$
G_{\max} = \max_{1 \le i \le K} \sum_{t=1}^T x_i(t)
$$

be the return of the best single arm. Let $\delta \in (0, 1)$, and run [Exp3.P](exp3-p.md) with the parameters

$$
\gamma = \min\Big\{\frac{3}{5},\ 2\sqrt{\frac{3}{5}\,\frac{K \ln K}{T}}\Big\}
\qquad\text{and}\qquad
\alpha = 2\sqrt{\ln(KT/\delta)}
$$

on $x$, drawing the arms $i_1, \dots, i_T$ from its [action law](action-law.md) on $x$, and let
$G_{\mathrm{Exp3.P}} = \sum_{t=1}^T x_{i_t}(t)$ be its return. Then, with probability at least $1 - \delta$,

$$
G_{\max} - G_{\mathrm{Exp3.P}}
  \le 4\sqrt{KT \ln\frac{KT}{\delta}} + 4\sqrt{\frac{5}{3}\,KT \ln K} + 8\ln\frac{KT}{\delta}.
$$

Here $\ln$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
and $\sqrt{\cdot}$ the
[real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).
These values lie in the parameter ranges of Exp3.P, $\gamma \in (0, 1]$ and $\alpha > 0$, since $K \ge 2$ and
$\delta < 1 \le KT$. The source states the bound for every $\delta > 0$; the statement takes $\delta \in (0, 1)$, a
special case.

## Depends on

- [The Exp3.P algorithm](exp3-p.md)
- [Oblivious adversarial bandits](../oblivious-adversarial-bandits.md)
- [Action law of a policy on a reward table](action-law.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [The Exp3.P algorithm](exp3-p.md)
- [Action law of a policy on a reward table](action-law.md)
- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
- [Markov's inequality](../../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Quadratic upper bound for $e^{-x}$](../../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/exp-neg-le-one-sub-add-sq.md)
- [Quadratic bound on $e^x - 1 - x$ for $|x| \le 1$](../../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/abs-exp-sub-one-sub-id-le.md)
- [Weighted AM–GM inequality](../../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md)
- [Square of a sum is at most twice the sum of the squares](../../../../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/add-sq-le.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The Nonstochastic Multiarmed Bandit Problem", SIAM Journal on Computing 32(1) (2002), 48–77, Section 2 (the return $G_A$ and $G_{\max}$, pp. 51–52) and Theorem 6.3, a bound that holds with probability at least $1 - \delta$ on every assignment of rewards (p. 62). The version read is the published text. <https://doi.org/10.1137/S0097539701398375>
