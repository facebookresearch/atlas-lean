# Divergence decomposition for stochastic bandits

Let $k$ and $n$ be natural numbers, let $\nu = (P_1, \dots, P_k)$ and $\nu' = (P'_1, \dots, P'_k)$ be two
[stochastic $k$-armed bandits](../canonical-bandit-model/stochastic-bandit.md), whose reward laws $P_i$ and $P'_i$ are
[probability measures](../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on
$\mathbb{R}$ with its [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), and let $\pi$ be a
[policy](../canonical-bandit-model/policy.md). Let $\mathbb{P}_{\nu,\pi}$ and $\mathbb{P}_{\nu',\pi}$ be the
[canonical bandit models](../part-02/stochastic-k-armed-bandits-canonical-history-law-and-regret.md) of $\pi$ with $\nu$ and
with $\nu'$: the laws of the [history](../canonical-bandit-model/history.md) $(A_1, X_1, \dots, A_n, X_n)$ of $n$
rounds, probability measures on $(\{1, \dots, k\} \times \mathbb{R})^n$ with the product
[σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md). For each arm $i$, write
$\mathbb{E}_{\nu,\pi}[T_i(n)] = \sum_{t=1}^{n} \mathbb{P}_{\nu,\pi}(A_t = i)$ for the expected number of rounds
in which arm $i$ is chosen. Then

$$
D(\mathbb{P}_{\nu,\pi} \,\|\, \mathbb{P}_{\nu',\pi}) = \sum_{i=1}^{k} \mathbb{E}_{\nu,\pi}[T_i(n)] \, D(P_i \,\|\, P'_i),
$$

an equality in $[0, \infty]$, where $D$ is the [relative entropy of measures](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) and
$0 \cdot \infty = 0$; and, for each arm $i$, $\mathbb{E}_{\nu,\pi}[T_i(n)]$ is the expectation
$\int T_i(n) \, d\mathbb{P}_{\nu,\pi}$ of the [pull count](../canonical-bandit-model/pull-count.md) $T_i(n)$, an
[integral in $[0, \infty]$](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md).

## Remarks

In the formal statement, arms and rounds are counted from $0$: the arm $i$ is stored as $i - 1$, and the coordinate
$t$ of a history holds round $t + 1$.

*The textbook statement.* Lattimore and Szepesvári open Chapter 15 (p. 198) with "In what follows, we fix the horizon
$n > 0$ and the number of actions $k > 1$." In that setting, their Lemma 15.1 (p. 198) states: "Let
$\nu = (P_1, \dots, P_k)$ be the reward distributions associated with one $k$-armed bandit, and let
$\nu' = (P'_1, \dots, P'_k)$ be the reward distributions associated with another $k$-armed bandit. Fix some policy
$\pi$ and let $\mathbb{P}_\nu = \mathbb{P}_{\nu\pi}$ and $\mathbb{P}_{\nu'} = \mathbb{P}_{\nu'\pi}$ be the
probability measures on the canonical bandit model (Section 4.6) induced by the $n$-round interconnection of $\pi$ and
$\nu$ (respectively, $\pi$ and $\nu'$). Then," followed by its display (15.1):

$$
D(\mathbb{P}_\nu, \mathbb{P}_{\nu'}) = \sum_{i=1}^{k} \mathbb{E}_\nu[T_i(n)] \, D(P_i, P'_i) . \qquad (15.1)
$$

Here $\mathbb{E}_\nu[T_i(n)]$ is the expected number of rounds in which arm $i$ is chosen under $\mathbb{P}_\nu$
(Section 4.5).

*The extension.* The statement above holds for every $n$ and $k$, including one arm and the empty horizon $n = 0$, at
which both sides are $0$; for $n > 0$ and $k > 1$ it is Lemma 15.1, with the same values. For $k = 0$ there is no
policy, since there is no probability measure on the empty set of arms.

*The expected pull counts.* The first equality writes the expected pull count of arm $i$ as
$\sum_{t=1}^{n} \mathbb{P}_{\nu,\pi}(A_t = i)$. The second part of the statement, that this sum is the integral
$\int T_i(n) \, d\mathbb{P}_{\nu,\pi}$ of the pull count, identifies it with the expectation that the lemma's
$\mathbb{E}_\nu[T_i(n)]$ denotes; Lemma 15.1 itself states only (15.1).

## Proof

By induction on $n$. For $n = 0$ both laws are the point mass at the empty history, and both sides are $0$.

For the step from $n$ to $n + 1$, write $\mathbb{P}^{(n)}$ and $\mathbb{P}'^{(n)}$ for the canonical bandit models
of $n$ rounds with $\nu$ and with $\nu'$, let $\rho = \mathbb{P}^{(n)} \otimes \pi_{n+1}$ and
$\rho' = \mathbb{P}'^{(n)} \otimes \pi_{n+1}$ be the composition-products with the policy's kernel of round
$n + 1$, laws of a history of $n$ rounds and an arm, and let $R$ and $R'$ be the
[reward kernels](../canonical-bandit-model/reward-kernel.md) of round $n + 1$ of $\nu$ and of $\nu'$, which map
$(h, a)$ to $P_a$ and to $P'_a$. By construction, $\mathbb{P}^{(n+1)}$ and $\mathbb{P}'^{(n+1)}$ are the images of
$\rho \otimes R$ and $\rho' \otimes R'$ under the map $((h, a), x) \mapsto (h, (a, x))$ that appends a round to a
history. This map is a measurable bijection with a measurable inverse, so the
[data-processing inequality](../../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md),
applied to the map and to its inverse, gives
$D(\mathbb{P}^{(n+1)} \,\|\, \mathbb{P}'^{(n+1)}) = D(\rho \otimes R \,\|\, \rho' \otimes R')$.

The [chain rule](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md) gives
$D(\rho \otimes R \,\|\, \rho' \otimes R') = D(\rho \,\|\, \rho') + D(\rho \otimes R \,\|\, \rho \otimes R')$, and,
applied to $\rho$ and $\rho'$, which use the same kernel,
$D(\rho \,\|\, \rho') = D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)}) + D(\rho \,\|\, \rho) = D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)})$.

For the last term, the conditional relative entropy $D(\rho \otimes R \,\|\, \rho \otimes R')$ of two kernels into
$\mathbb{R}$, whose σ-algebra is countably generated, is the $\rho$-average
$\int D(R(h, a) \,\|\, R'(h, a)) \, d\rho(h, a)$ of the relative entropies of their values, in $[0, \infty]$. As the
reward kernels depend on the arm only, this is $\int D(P_a \,\|\, P'_a) \, d\rho(h, a)$, an integral of a function
of the arm, which takes finitely many values: it is
$\sum_i \rho(\{(h, a) : a = i\}) \, D(P_i \,\|\, P'_i) = \sum_i \mathbb{P}^{(n+1)}(A_{n+1} = i) \, D(P_i \,\|\, P'_i)$,
with $0 \cdot \infty = 0$, as $\rho$ is the law of the history of the first $n$ rounds and the arm of round $n + 1$.

Finally, the image of $\mathbb{P}^{(n+1)}$ under dropping the last round is $\mathbb{P}^{(n)}$, so
$\mathbb{P}^{(n)}(A_t = i) = \mathbb{P}^{(n+1)}(A_t = i)$ for $t \le n$. Adding the last term to the induction
hypothesis for $D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)})$ gives the formula for $n + 1$ rounds.

For the expectation of the pull count, $T_i(n) = \sum_{t=1}^{n} \mathbf{1}_{\{A_t = i\}}$, so its integral is
$\sum_t \mathbb{P}_{\nu,\pi}(A_t = i)$, by additivity of the integral and the integral of an indicator.

## Related topics

- [Minimax regret lower bound for Gaussian bandits](minimax-regret-lower-bound-for-gaussian-bandits.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Lemma 15.1
  (divergence decomposition), p. 198, on the canonical bandit model of Section 4.6, with $\mathbb{E}_\nu[T_i(n)]$
  the expected number of pulls of arm $i$ (Section 4.5), for a horizon $n > 0$ and $k > 1$ arms, fixed at the start
  of Chapter 15 (p. 198). The statement above extends it to every $n$ and $k$, with the same values for $n > 0$ and
  $k > 1$. <https://tor-lattimore.com/downloads/book/book.pdf>
