# Regret of Exp3 for adversarial bandits

Let $k \ge 2$ be a number of arms, $n \ge 1$ a horizon and $x \in [0,1]^{n \times k}$ the reward table of an
[oblivious adversarial bandit](oblivious-adversarial-bandits.md). For a learning rate $\eta > 0$, Exp3 is the
[policy](oblivious-adversarial-bandit-model/policy.md) that, in round $t$ and at the history
$h = (a_1, r_1, \dots, a_{t-1}, r_{t-1})$ of the arms chosen and the rewards observed in the earlier rounds, chooses arm
$j$ with probability

$$
P_t(j \mid h) =
  \frac{\exp\big(-\eta \sum_{s < t} \hat Y_s(j)\big)}{\sum_{l=1}^k \exp\big(-\eta \sum_{s < t} \hat Y_s(l)\big)},
\qquad
\hat Y_s(j) = \frac{\mathbb{1}[a_s = j]\,(1 - r_s)}{P_s(j \mid a_1, r_1, \dots, a_{s-1}, r_{s-1})}.
$$

This defines $P_t$ by recursion on $t$: $P_1$ is uniform, and every probability $P_s(j \mid \cdot)$ is positive, so the
importance-weighted loss estimates $\hat Y_s(j)$ are well defined. Then the [regret](oblivious-adversarial-bandits.md)
$R_n$ of Exp3 on $x$ satisfies

$$
R_n \le 2\sqrt{nk \log k} \quad \text{for } \eta = \sqrt{\log(k)/(nk)}, \qquad
R_n \le \sqrt{2nk \log k} \quad \text{for } \eta = \sqrt{2\log(k)/(nk)},
$$

where $\log$ is the
[real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and
$\sqrt{\cdot}$ the
[real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md).

## Remarks

The source writes Exp3 with the reward estimates $\hat X_s(j) = 1 - \hat Y_s(j)$, choosing arm $j$ with probability
proportional to $\exp(\eta \hat S_{t-1,j})$, where $\hat S_{t-1,j} = \sum_{s < t} \hat X_s(j)$ (Eq. (11.7) and Algorithm
9). As $\hat S_{t-1,j} = (t - 1) - \sum_{s < t} \hat Y_s(j)$, the factor $e^{\eta(t-1)}$ cancels and the two
distributions agree. The hypotheses $k \ge 2$ and $n \ge 1$ make the two learning rates positive; with one arm or no
rounds the regret is $0$. The proof gives $R_n \le \log(k)/\eta + \eta n k$ and $R_n \le \log(k)/\eta + \eta n k / 2$
for every $\eta > 0$; the two learning rates minimize these bounds.

*The textbook statements.* Lattimore and Szepesvári (Section 11.1, p. 148) fix $k > 1$ arms and call any sequence of
reward vectors $(x_t)_{t=1}^n$ with $x_t \in [0, 1]^k$ a $k$-armed adversarial bandit. Their Theorem 11.1 (p. 153)
bounds the regret of Exp3 (Algorithm 9), run on any $x \in [0, 1]^{n \times k}$ with learning rate
$\eta = \sqrt{\log(k)/(nk)}$, by $R_n(\pi, x) \le 2\sqrt{nk \log(k)}$; their Theorem 11.2 (p. 156) gives, for
the learning rate $\eta = \sqrt{2 \log(k)/(nk)}$, the bound $R_n(\pi, x) \le \sqrt{2nk \log(k)}$. The statement above
gives both bounds, for the same $k \ge 2$, and states $n \ge 1$, which the two theorems leave implicit.

## Proof

Let $y = 1 - x \in [0,1]^{n \times k}$ be the loss table. For a sequence of arms $a = (a_1, \dots, a_n)$, the history of
the first $t - 1$ rounds of play of $a$ on $x$ is $(a_1, x_{1,a_1}, \dots, a_{t-1}, x_{t-1,a_{t-1}})$; let $P_t(a)$ be
the distribution of Exp3 at that history and
$\hat Y_t(a) = \big(\mathbb{1}[a_t = j]\, y_{t,j} / P_t(a)(j)\big)_{j \le k}$, a nonnegative vector, as
$y \in [0,1]^{n \times k}$. Both depend only on $a_1, \dots, a_t$.

1. *Exp3 runs Hedge on the estimates.* For every $a$, by the
   [closed form of the Hedge weights](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/weights-apply.md), the
   [Hedge weights](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/weights.md) from unit weights with learning rate
   $\eta$ after the loss vectors $\hat Y_1(a), \dots, \hat Y_{t-1}(a)$ are $e^{-\eta \sum_{s<t} \hat Y_s(a)(j)}$, so
   $P_t(a)$ is the distribution that Hedge plays in round $t$. With the $k$ arms as experts, the
   [loss of the Hedge algorithm](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/alg-loss.md) on these loss vectors
   is $\sum_t \sum_j P_t(a)(j) \hat Y_t(a)(j)$, the
   [total loss of arm $i$](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/expert-loss.md) is
   $\sum_t \hat Y_t(a)(i)$, and the
   [summed second moments](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/alg-sq.md) are
   $\sum_t \sum_j P_t(a)(j) \hat Y_t(a)(j)^2$. The losses are
   [nonnegative](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/nonneg.md), so
   [the second-order Hedge bound](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/alg-loss-le-sq.md) gives, for every
   arm $i$, $\sum_t \sum_j P_t(a)(j) \hat Y_t(a)(j) \le \sum_t \hat Y_t(a)(i) + \eta Q(a) + \log(k)/\eta$, where
   $Q(a) = \sum_t \sum_j P_t(a)(j) \hat Y_t(a)(j)^2$, and
   [the bound with coefficient $\eta/2$](../../../online-learning-and-boosting/prediction-with-expert-advice/hedge-algorithm/alg-loss-le-half-sq.md)
   gives the same with $\eta Q(a)/2$ in place of $\eta Q(a)$.
2. *Two identities.* For every $a$ and $t$, $\sum_j P_t(a)(j) \hat Y_t(a)(j) = y_{t,a_t}$ and
   $\sum_j P_t(a)(j) \hat Y_t(a)(j)^2 = y_{t,a_t}^2 / P_t(a)(a_t)$.
3. *Expectations.* Let $A = (A_1, \dots, A_n)$ have the [action law](oblivious-adversarial-bandit-model/action-law.md)
   of Exp3 on $x$. By the [product formula](action-law-of-a-bandit-policy-on-a-fixed-reward-table.md), the marginal of
   $(A_1, \dots, A_t)$ gives $(a_1, \dots, a_t)$ the mass of $(a_1, \dots, a_{t-1})$ times $P_t(a)(a_t)$, so for every
   real function $f$ of the first $t$ arms,
   $\mathbb{E}[f(A_1, \dots, A_t)] = \mathbb{E}\big[\sum_j P_t(A)(j)\, f(A_1, \dots, A_{t-1}, j)\big]$, the
   [expectation](../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)
   being a finite sum. For every arm $i$, $\hat Y_t(a)(i)$ is the
   [EXP3 importance-weighted loss estimate](../../../../../Probability/moments/exp3-loss-estimator/loss-est.md)
   $\hat l_{a_t,i}$ for the $k$ arms (numbered from $0$ there), the vector $p = P_t(a)$, which depends only on
   $a_1, \dots, a_{t-1}$, and the losses $l = (y_{t,j})_{j \le k}$. As $P_t(A)(i) \ne 0$,
   [its unbiasedness](../../../../../Probability/moments/exp3-loss-estimator/loss-est-expectation.md) gives
   $\sum_j P_t(A)(j)\, \hat l_{j,i} = y_{t,i}$, so $\mathbb{E}[\hat Y_t(A)(i)] = y_{t,i}$. In the same way,
   $\mathbb{E}\big[y_{t,A_t}^2 / P_t(A)(A_t)\big] = \sum_j y_{t,j}^2 \le k$.
4. *Conclusion.* By steps 2 and 3, linearity and monotonicity of the expectation, the expectation of the first bound of
   step 1 gives $\mathbb{E}\big[\sum_t y_{t,A_t}\big] \le \sum_t y_{t,i} + \eta n k + \log(k)/\eta$ for every arm $i$.
   As $R_n = \mathbb{E}\big[\sum_t y_{t,A_t}\big] - \min_i \sum_t y_{t,i}$
   ([regret as expected loss minus the smallest loss](regret-eq-expect-sub-inf.md)), $R_n \le \log(k)/\eta + \eta n k$,
   which is $2\sqrt{nk \log k}$ for $\eta = \sqrt{\log(k)/(nk)}$; here $\log k > 0$, so $\eta > 0$. The second bound of
   step 1 gives in the same way $R_n \le \log(k)/\eta + \eta n k / 2$, which is $\sqrt{2nk\log k}$ for
   $\eta = \sqrt{2\log(k)/(nk)}$.

## Related topics

- [Exp3 with uniform mixing](../../../online-learning-and-boosting/prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md):
  the Exp3 of Auer, Cesa-Bianchi, Freund and Schapire, which mixes the exponential weights with the uniform distribution
  and estimates the gains, a different algorithm with a different bound.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy): Section 11.1
  (p. 148), Section 11.3 (Exp3, Eq. (11.7), p. 152), Algorithm 9 and Theorem 11.1 (p. 153) with its proof
  (pp. 153–155), and Theorem 11.2 (p. 156) with its proof (pp. 156–157).
  <https://tor-lattimore.com/downloads/book/book.pdf>
