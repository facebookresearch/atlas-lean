# Date-event contingent-commodity exchange economy

A contingent-commodity exchange economy models uncertainty by indexing each physical good by both the date and the realized state of nature, embedding stochastic trade directly into finite-dimensional Arrow–Debreu commodity space.

Let $I$ be a finite nonempty set of consumers, let $L \ge 1$ be the number of physical commodities per date-event node, and let $S$ be a finite nonempty set of date-1 states of nature. The set of date-event nodes $\mathcal{N}$ is either $\{0\} \cup S$, with node $0$ denoting date $0$, or $S$ alone, for a one-period economy with no date-0 good.

The **contingent commodity space** is $\mathbb{R}^{L |\mathcal{N}|}$, with nonnegative consumption set $X_i = \mathbb{R}_+^{L |\mathcal{N}|}$ for each consumer $i \in I$. Each consumer $i \in I$ is endowed with a contingent bundle $\omega_i = (\omega_{i,n})_{n \in \mathcal{N}} \in X_i$ (with aggregate endowment $\sum_{i \in I} \omega_i \gg 0$) and a utility function $U_i : X_i \to \mathbb{R}$ over state-contingent consumption plans $x_i = (x_{i,n})_{n \in \mathcal{N}} \in X_i$.

## Depends on

- [Pure exchange economy](../../first-welfare-theorem/exchange-economy.md)

## Proof depends on

None.

## Sources

- Gerard Debreu, *Theory of Value: An Axiomatic Analysis of Economic Equilibrium*, Cowles Foundation Monograph 17, Yale University Press, 1959, [publisher](https://cowles.yale.edu/publications/monographs/theory-value), Chapter 7, Sections 7.1–7.6 (pp. 98–102).
- Kenneth J. Arrow, "The Role of Securities in the Optimal Allocation of Risk-bearing", *The Review of Economic Studies* 31(2):91–96, 1964, [doi:10.2307/2296188](https://doi.org/10.2307/2296188), Section 1 (pp. 91–93).
