
# The single-type stationary distribution and its moments

In the [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md) with one type, $N = 1$, write $\upsilon \in (0, 1)$ for the survival probability, $G$ for the gross growth rate and $\psi(z) = \mathbb E[G^z]$. Then:

1. $S_t$ has a unique stationary distribution;
2. for a stationary $S$ and real $z$,

    $$\mathbb E[S^z] = \frac{1 - \upsilon}{1 - \upsilon \psi(z)} \quad \text{if } \upsilon \psi(z) < 1.$$

## Depends on

- [Markov multiplicative process with reset](markov-multiplicative-process-with-reset.md)

## Proof depends on

None: this is the $N = 1$ case of Propositions 3 and 4 of the source.

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 4, Proposition 3 and Proposition 4 specialized to $N = 1$, where $A(z) = \upsilon \psi(z)$, $r = 1 - \upsilon$ and $\varpi = 1$.
