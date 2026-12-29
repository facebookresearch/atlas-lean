# Expected regret of Exp4 against the best expert

Let $K \ge 1$ be a number of arms, $T \ge 1$ a horizon and $x = (x_j(t)) \in [0, 1]^{T \times K}$ the reward table of a
$K$-armed [oblivious adversarial bandit](../oblivious-adversarial-bandits.md). Let $N \ge 1$ experts be given, as for
[Exp4](exp4.md): each expert $i \in \{1, \dots, N\}$ is a sequence of probability vectors $\xi^i(t) \in [0, 1]^K$,
$\sum_{j=1}^K \xi^i_j(t) = 1$, fixed before play. Suppose that the family of experts includes the uniform expert: some
expert $i$ has $\xi^i_j(t) = 1/K$ for every round $t$ and every arm $j$. Let

$$
\tilde G_{\max} = \max_{1 \le i \le N} \sum_{t=1}^T \xi^i(t) \cdot x(t),
\qquad
\xi^i(t) \cdot x(t) = \sum_{j=1}^K \xi^i_j(t)\,x_j(t),
$$

be the best expert's expected return. For $\gamma \in (0, 1]$, let $G_{\mathrm{Exp4}} = \sum_{t=1}^T x_{i_t}(t)$
be the return of [Exp4](exp4.md) with parameter $\gamma$ and this advice, where the arms $i_1, \dots, i_T$ are drawn
from its [action law](action-law.md) on $x$, and let $\mathbb{E}[G_{\mathrm{Exp4}}]$ be its expectation under that
law. Then

$$
\tilde G_{\max} - \mathbb{E}[G_{\mathrm{Exp4}}] \le (e - 1)\gamma\,\tilde G_{\max} + \frac{K \ln N}{\gamma},
$$

where $\ln$ is the
[real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md).

## Remarks

The source's claims beyond the statement above. The source remarks that a weaker condition than containing the
uniform expert suffices: that some convex combination of the experts equal the uniform expert, that is, that there are
nonnegative numbers $\alpha_1, \dots, \alpha_N$ with $\sum_{j=1}^N \alpha_j = 1$ and $\sum_{j=1}^N \alpha_j \xi^j_i(t) = 1/K$
for every round $t$ and every arm $i$ (Section 7, footnote 3, p. 65). The source states this without proof.

## Depends on

- [The Exp4 algorithm](exp4.md)
- [Oblivious adversarial bandits](../oblivious-adversarial-bandits.md)
- [Action law of a policy on a reward table](action-law.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [The Exp4 algorithm](exp4.md)
- [Action law of a policy on a reward table](action-law.md)
- [Importance weighting is unbiased](../../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/sum-mul-importance-estimate.md)
- [Second moment of an Exp4 arm estimate](../../contextual-bandits-and-bellman-complexity-measures/oracle-efficient-contextual-bandits/exp4-arm-second-moment.md)
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Quadratic upper bound for $e^x$ on $[0, 1]$ with constant $e - 2$](../../../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/quadratic-upper-bound-for-e-x-on-the-unit-interval.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, "The Nonstochastic Multiarmed Bandit Problem", SIAM Journal on Computing 32(1) (2002), 48–77, Section 2 (the return $G_A$, pp. 51–52) and Section 7 (the experts, the uniform expert, $\tilde G_{\max}$ and Theorem 7.1, which holds on every assignment of rewards, p. 65). The version read is the published text. <https://doi.org/10.1137/S0097539701398375>
