# Strict lower deviation under predictable sampling

Let $(\mathcal F_t)_{t\ge0}$ be a filtration on a probability space. Let $X_1,X_2,\ldots$ be independent
$[0,1]$-valued random variables with common mean $\mu$. For every $t\ge0$, the observations through $t$ are
$\mathcal F_t$-measurable and each $X_s$ with $s>t$ is independent of $\mathcal F_t$. Let $B_t\in\{0,1\}$
be predictable: $B_t$ is $\mathcal F_{t-1}$-measurable for $t\ge1$.

For an integer $n\ge2$, put $N=\sum_{t=1}^n B_t$ and, on $N>0$, let
$\widehat\mu=\sum_{t=1}^n B_t X_t/N$. Write $d$ for the binary relative entropy in nats. For every $\delta>0$,

$$
\mathbb P\{N>0,\ \widehat\mu<\mu,\ N d(\widehat\mu,\mu)>\delta\}
\le e\,\lceil\delta\log n\rceil\,e^{-\delta}.
$$

For $N>0$ and $\widehat\mu<1$ this is the event that the largest $q\in[0,1]$ satisfying
$N d(\widehat\mu,q)\le\delta$ falls strictly below $\mu$. The event formulation needs no sample mean at $N=0$.
It excludes $\widehat\mu=1$ and includes the endpoint means $\mu=0$ and $\mu=1$ in the quantification.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Predictable sequence](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/predictable-sequence.md)
- [Binary Relative Entropy](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Binary Relative Entropy Term](../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-term.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Markov's inequality](../../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Sources

- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf), COLT 2011, PMLR 19, 359–376, §2, p. 362 (endpoint conventions), and Appendix A, Lemma 9 and Theorem 10, pp. 374–376, especially the event equivalence after (7), p. 375. This page uses that event on positive counts and takes $n\ge2$; the printed right side vanishes at $n=1$.
