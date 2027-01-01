# An attractor criterion for decisiveness

Let $K$ be a Markov kernel on a measurable space $S$, $P_\mu$ its path law from an initial probability $\mu$, and $F D$ the event of visiting a measurable set $D$, possibly at time zero. For measurable $B\subseteq S$, put $\widetilde B=\{s:P_{\delta_s}(F B)=0\}$, with $\delta_s$ the point mass at $s$.

Let $A\subseteq S$ be measurable and satisfy $P_\mu(F A)=1$ for every $\mu$. Suppose some $p>0$ satisfies $P_\nu(F B)\ge p$ for every probability law $\nu$ concentrated on $A\setminus\widetilde B$. Then $P_\mu(F B\cup F\widetilde B)=1$ for every initial probability $\mu$.

## Depends on

- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Markov chain path measure](../../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)
- [Point mass on a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Repeated visits with a uniform hitting bound](repeated-visits-with-a-uniform-hitting-bound.md)

## Expansion

Record that an attractor is visited infinitely often almost surely and that the avoid-set is measurable. Then apply the repeated-visit bound outside the avoid-set.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, Definitions 2.1, 2.4 and 2.5, pp. 152–153 (path law, attractor and decisiveness); Proposition 2.8, p. 154 (criterion).
