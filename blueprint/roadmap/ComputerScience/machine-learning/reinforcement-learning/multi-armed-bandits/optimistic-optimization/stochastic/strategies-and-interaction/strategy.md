# Strategy

Let $(\mathcal X, \mathcal A)$ be a measurable space. A *strategy* is a sequence $(\pi_t)_{t \ge 1}$ of probability
kernels, where $\pi_t$ goes from the [histories](history.md) of length $t - 1$ to $\mathcal X$; as there is one history
of length $0$, $\pi_1$ is a probability measure on $\mathcal X$. In the formal statement, rounds are counted from $0$:
the kernel indexed by $t$ goes from the histories of length $t$, and it is $\pi_{t+1}$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2, where a strategy is an infinite sequence of
  measurable maps from the spaces of past observations to the probability measures on $\mathcal X$.
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Section 4.7 (the
  policy as a sequence of probability kernels). <https://tor-lattimore.com/downloads/book/book.pdf>
