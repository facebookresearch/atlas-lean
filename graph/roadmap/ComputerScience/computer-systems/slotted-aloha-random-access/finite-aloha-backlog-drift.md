# One-slot backlog drift in finite slotted Aloha

Run slotted Aloha with $m\ge 1$ nodes, no buffering (6a), aggregate arrival
rate $\lambda\ge 0$ and fixed retransmission probability $0<q_r\le 1$.
Put $q_a=1-e^{-\lambda/m}$. Let $(N_t)$ be the backlog chain of the backlog
transition page, with its slot and arrival conventions (arrivals start one
slot before slot $0$), started from a backlogged set of size
$n\in\{0,\ldots,m\}$ at slot $0$. Let $N'=N_1$ be its state after one slot and let
$P_{\mathrm{succ}}(n)$ be the probability of a successful transmission in
that slot.

Writing $\mathbb E_n$ for expectation under this starting law, the drift is

$$D_n=\mathbb E_n[N'-n]=(m-n)q_a-P_{\mathrm{succ}}(n).$$

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Backlog transition matrix in finite slotted Aloha](finite-aloha-backlog-transitions.md)
- [Success probability in finite slotted Aloha](finite-aloha-success-probability.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Mean of a binomial law in `ℝ≥0∞`](../../../Probability/distributions/discrete/lintegral-nat-cast-binomial.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Expectation of a sum of indicators](../../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992,
  [first author's copy of Chapter 4](https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf),
  §4.2.2, pp. 278–279, retry rule and backlog chain (4.1)–(4.3); p. 280,
  expected change in backlog and (4.4)–(4.5).
