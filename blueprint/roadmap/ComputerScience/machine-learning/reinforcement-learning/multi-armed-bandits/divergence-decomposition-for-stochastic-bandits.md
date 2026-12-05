# Divergence decomposition for stochastic bandits

Let $k \ge 1$ and $n \ge 0$ be integers, let $\nu = (P_1, \dots, P_k)$ and $\nu' = (P'_1, \dots, P'_k)$ be two
[stochastic $k$-armed bandits](canonical-bandit-model/stochastic-bandit.md), whose reward distributions $P_i$ and
$P'_i$ are [probability measures](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
on $\mathbb{R}$ with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), and let $\pi$ be a
[policy](canonical-bandit-model/policy.md). Let $\mathbb{P}_{\nu,\pi}$ and $\mathbb{P}_{\nu',\pi}$ be the
[canonical bandit models](stochastic-k-armed-bandits-canonical-history-law-and-regret.md) of $\pi$ with $\nu$ and
with $\nu'$: the laws of the [history](canonical-bandit-model/history.md) $(A_1, X_1, \dots, A_n, X_n)$ of $n$
rounds, probability measures on $(\{1, \dots, k\} \times \mathbb{R})^n$ with the product σ-algebra built from the discrete
[σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md) on the arms and the Borel σ-algebra on $\mathbb{R}$. For each arm $i$, write
$\mathbb{E}_{\nu,\pi}[T_i(n)] = \sum_{t=1}^{n} \mathbb{P}_{\nu,\pi}(A_t = i)$ for the expected number of rounds
in which arm $i$ is chosen, that is, of its [pull count](canonical-bandit-model/pull-count.md) $T_i(n)$. Then

$$
D(\mathbb{P}_{\nu,\pi} \,\|\, \mathbb{P}_{\nu',\pi}) = \sum_{i=1}^{k} \mathbb{E}_{\nu,\pi}[T_i(n)] \, D(P_i \,\|\, P'_i),
$$

an equality in $[0, \infty]$, where $D$ is the [relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) and
$0 \cdot \infty = 0$.

## Proof

By induction on $n$. For $n = 0$ both laws are the point mass at the empty history, and both sides are $0$.

For the step from $n$ to $n + 1$, write $\mathbb{P}^{(n)}$ and $\mathbb{P}'^{(n)}$ for the canonical bandit models
of $n$ rounds with $\nu$ and with $\nu'$, let $\rho = \mathbb{P}^{(n)} \otimes \pi_{n+1}$ and
$\rho' = \mathbb{P}'^{(n)} \otimes \pi_{n+1}$ be the composition-products with the policy's kernel of round
$n + 1$, laws of a history of $n$ rounds and an arm, and let $R$ and $R'$ be the
[reward kernels](canonical-bandit-model/reward-kernel.md) of round $n + 1$ of $\nu$ and of $\nu'$, which map
$(h, a)$ to $P_a$ and to $P'_a$. By construction, $\mathbb{P}^{(n+1)}$ and $\mathbb{P}'^{(n+1)}$ are the images of
$\rho \otimes R$ and $\rho' \otimes R'$ under the map $((h, a), x) \mapsto (h, (a, x))$ that appends a round to a
history. This map is a measurable bijection with a measurable inverse, so the
[data-processing inequality](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md),
applied to the map and to its inverse, gives
$D(\mathbb{P}^{(n+1)} \,\|\, \mathbb{P}'^{(n+1)}) = D(\rho \otimes R \,\|\, \rho' \otimes R')$.

The [chain rule](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md) gives
$D(\rho \otimes R \,\|\, \rho' \otimes R') = D(\rho \,\|\, \rho') + D(\rho \otimes R \,\|\, \rho \otimes R')$, and,
applied to $\rho$ and $\rho'$, which use the same kernel,
$D(\rho \,\|\, \rho') = D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)}) + D(\rho \,\|\, \rho) = D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)})$.

For the last term, let $\rho_i$ be the restriction of $\rho$ to the pairs $(h, a)$ with $a = i$, so that
$\rho = \sum_i \rho_i$ and $\rho_i$ has total mass $\mathbb{P}^{(n+1)}(A_{n+1} = i)$. As the reward kernels depend on
the arm only, $\rho \otimes R = \sum_i \rho_i \times P_i$ and $\rho \otimes R' = \sum_i \rho_i \times P'_i$, products
of measures, whose $i$-th terms are both concentrated on the set $\{((h, a), x) : a = i\}$; these sets are
disjoint. On each of them the Radon–Nikodym derivative of the sum is that of its $i$-th term, so the relative
entropy is the sum of those of the terms (for each term $D(\mu \,\|\, \mu')$ with $\mu \ll \mu'$ and an integrable
log-likelihood ratio, the real number $\int \log \frac{d\mu}{d\mu'} \, d\mu + \mu'(\Omega) - \mu(\Omega)$ inside the
maximum of the definition is nonnegative, so the maxima with $0$ add up), infinite when one of them is:
$D(\rho \otimes R \,\|\, \rho \otimes R') = \sum_i D(\rho_i \times P_i \,\|\, \rho_i \times P'_i)$. A term with
$\rho_i = 0$ is $0$. Otherwise write $\rho_i = c_i \bar\rho_i$ with $c_i > 0$ and $\bar\rho_i$ a probability
measure. Exchanging the two factors, a measurable bijection with a measurable inverse as above, and the chain rule
for the constant kernel $\bar\rho_i$ give $D(P_i \times \bar\rho_i \,\|\, P'_i \times \bar\rho_i) = D(P_i \,\|\, P'_i)$,
and multiplying both measures by $c_i$ multiplies their relative entropy by $c_i$. So
$D(\rho \otimes R \,\|\, \rho \otimes R') = \sum_i \mathbb{P}^{(n+1)}(A_{n+1} = i) \, D(P_i \,\|\, P'_i)$, with
$0 \cdot \infty = 0$.

Finally, the image of $\mathbb{P}^{(n+1)}$ under dropping the last round is $\mathbb{P}^{(n)}$, so
$\mathbb{P}^{(n)}(A_t = i) = \mathbb{P}^{(n+1)}(A_t = i)$ for $t \le n$. Adding the last term to the induction
hypothesis for $D(\mathbb{P}^{(n)} \,\|\, \mathbb{P}'^{(n)})$ gives the formula for $n + 1$ rounds.

## Depends on

- [Stochastic k-armed bandits: canonical history law](stochastic-k-armed-bandits-canonical-history-law-and-regret.md)
- [Stochastic k-armed bandit](canonical-bandit-model/stochastic-bandit.md)
- [Policy for a stochastic bandit](canonical-bandit-model/policy.md)
- [History of a bandit interaction](canonical-bandit-model/history.md)
- [Pull count of an arm](canonical-bandit-model/pull-count.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Chain rule for the relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)
- [Data-processing inequality for the Kullback–Leibler divergence](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)
- [Reward kernel of a round](canonical-bandit-model/reward-kernel.md)

## Related topics

- [Minimax regret lower bound for Gaussian bandits](minimax-regret-lower-bound-for-gaussian-bandits.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Lemma 15.1
  (divergence decomposition), p. 198, on the canonical bandit model of Section 4.6, with $\mathbb{E}_\nu[T_i(n)]$
  the expected number of pulls of arm $i$ (Section 4.5). <https://tor-lattimore.com/downloads/book/book.pdf>
