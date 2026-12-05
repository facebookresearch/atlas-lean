# The second-order Hedge bound with coefficient $\eta/2$

Let $\eta > 0$, and let $\ell_1, \dots, \ell_T$ be loss vectors in $\mathbb{R}^n$ for $n$ experts with
[nonnegative losses](nonneg.md), $\ell_t(j) \ge 0$ for all $t$ and $j$. Run Hedge with learning rate $\eta$ from unit
weights, that is, with the [Hedge weights](weights.md) $w_1(j) = 1$ and $w_{t+1}(j) = w_t(j) e^{-\eta \ell_t(j)}$, and
let $x_t(j) = w_t(j) / \sum_k w_t(k)$ be the distribution played in round $t$. Then for every expert $i$,

$$
\sum_{t=1}^T \sum_j x_t(j) \ell_t(j) \le \sum_{t=1}^T \ell_t(i) + \frac{\eta}{2} \sum_{t=1}^T \sum_j x_t(j) \ell_t(j)^2
  + \frac{\log n}{\eta}.
$$

The left side is the [loss of the Hedge algorithm](alg-loss.md) from unit weights, the first sum on the right is the
[total loss of expert $i$](expert-loss.md), and the double sum on the right is the
[summed second moments of the Hedge losses](alg-sq.md) from unit weights; $\log$ is the
[real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md).

## Remarks

The bound has half the coefficient of the second moments in [the second-order Hedge bound](alg-loss-le-sq.md), under the
same hypotheses: the quadratic bound $e^{-y} \le 1 - y + y^2/2$ for $y \ge 0$ replaces $e^{-y} \le 1 - y + y^2$.

## Proof

1. *A quadratic bound.* For $y \ge 0$, $e^{-y} \le 1 - y + y^2/2$. Indeed $1 - y + y^2/2 = ((1 - y)^2 + 1)/2 > 0$ and
   $e^{y} \ge 1 + y + y^2/2$, as every term of the exponential series is nonnegative, so
   $e^{y}(1 - y + y^2/2) \ge (1 + y + y^2/2)(1 - y + y^2/2) = 1 + y^4/4 \ge 1$.
2. *One round.* Let $w$ be positive weights with [total weight](total.md) $W = \sum_j w_j$, let $\ell$ be a nonnegative
   loss vector, and let $w'$ be the [Hedge update](update.md) of $w$, $w'_j = w_j e^{-\eta \ell_j}$, with total weight
   $W'$. Let $L = \sum_j w_j \ell_j / W$ and $Q = \sum_j w_j \ell_j^2 / W$ be the [loss of the round](round-loss.md) and
   its [weighted second moment](round-sq.md). Step 1 at $y = \eta \ell_j$, multiplied by $w_j > 0$ and summed over $j$,
   gives $W' \le W - \eta W L + \frac{\eta^2}{2} W Q = W\big(1 - \eta L + \frac{\eta^2}{2} Q\big)$, and
   $1 + z \le e^{z}$ gives $W' \le W \exp\big(-\eta L + \frac{\eta^2}{2} Q\big)$. The updated weights are positive.
3. *All rounds.* By induction on the list of rounds, splitting off the first round, as the Hedge weights, the loss of
   the algorithm and the summed second moments are defined by recursion on it: for positive initial weights $w$ with
   total $W$, the total weight after the $T$ rounds is at most
   $W \exp\big(-\eta L_{\mathrm{alg}} + \frac{\eta^2}{2} Q_{\mathrm{alg}}\big)$, where $L_{\mathrm{alg}}$ and
   $Q_{\mathrm{alg}}$ are the loss of the algorithm and the summed second moments of the run from $w$. From unit
   weights, $W = n$.
4. *Conclusion.* By the [closed form of the Hedge weights](weights-apply.md), the weight of expert $i$ after the $T$
   rounds from unit weights is $e^{-\eta \sum_t \ell_t(i)}$; it is at most the total weight, as all weights are
   positive. Since the real logarithm is increasing on $(0, \infty)$, with $\log e^{z} = z$ and
   $\log(n e^{z}) = \log n + z$ for $n > 0$, step 3 gives
   $-\eta \sum_t \ell_t(i) \le \log n - \eta L_{\mathrm{alg}} + \frac{\eta^2}{2} Q_{\mathrm{alg}}$, and dividing by
   $\eta > 0$ gives the bound. The expert $i$ exists, so $n \ge 1$.

This is the argument of [the second-order Hedge bound](alg-loss-le-sq.md), with step 1 in place of
$e^{-y} \le 1 - y + y^2$.

## Depends on

- [Hedge weight update](update.md)
- [Hedge weights after a sequence of rounds](weights.md)
- [Total weight of the Hedge experts](total.md)
- [Loss of a Hedge round](round-loss.md)
- [Weighted second moment of a Hedge round](round-sq.md)
- [Loss of the Hedge algorithm](alg-loss.md)
- [Summed second moments of the Hedge losses](alg-sq.md)
- [Total loss of an expert](expert-loss.md)
- [Nonnegative losses](nonneg.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Closed form of the Hedge weights](weights-apply.md)
- [Termwise comparison of finite sums](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Multiplying a finite sum by a constant](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Eq. (11.14)
  (p. 155), $\exp(x) \le 1 + x + x^2/2$ for $x \le 0$, and the proof of Theorem 11.2 (pp. 156–157), which runs this
  argument on the loss estimates of Exp3. <https://tor-lattimore.com/downloads/book/book.pdf>
- S. Bubeck and N. Cesa-Bianchi, "Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems",
  Foundations and Trends in Machine Learning 5(1) (2012), 1–122, <https://doi.org/10.1561/2200000024>: the proof of
  Theorem 3.1 (pp. 24–27 of arXiv:1204.5721v2), whose second step (p. 25) bounds the exponential weights of nonnegative
  losses with $\exp(-x) - 1 + x \le x^2/2$ for $x \ge 0$; with a constant learning rate, its first four steps
  (pp. 24–26) give this bound.
