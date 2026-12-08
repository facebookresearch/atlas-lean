# Universal record-count distribution for continuous symmetric random walks

For any continuous symmetric i.i.d. random walk of $n$ steps, the probability of observing exactly $m$ upper records is universally $\binom{2n - m + 1}{n} 2^{-(2n - m + 1)}$, independent of the jump distribution.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with a continuous symmetric distribution, and let $M_n \in \{1, \dots, n + 1\}$ be the number of upper records of $S_0 = 0, S_1, \dots, S_n$ (counting $S_0 = 0$ as the first record).

**Exact universal distribution.** For every $n \ge 0$ and every $m \in \{1, 2, \dots, n + 1\}$,

$$
\mathbb{P}(M_n = m) = \binom{2n - m + 1}{n} 2^{-(2n - m + 1)}.
$$

**Exact mean and square-root growth.** For every $n \ge 0$,

$$
\mathbb{E}[M_n] = (2n + 1)\binom{2n}{n} 4^{-n} \sim \frac{2}{\sqrt{\pi}} \sqrt{n} \qquad (n \to \infty).
$$

**Half-normal scaling limit.** As $n \to \infty$, $M_n / \sqrt{n}$ converges in distribution to $\sqrt{2}\,|Z|$ where $Z \sim \mathcal{N}(0, 1)$, with limiting density $\frac{1}{\sqrt{\pi}} e^{-x^2 / 4}$ on $(0, \infty)$. This contrasts with i.i.d. continuous sequences, where the record count grows logarithmically as $\ln n$.

## Depends on

- [Record values, record times, and record ages of a random walk](record-times-and-record-ages-of-random-walks.md)

## Proof depends on

- [Record values, record times, and record ages of a random walk](record-times-and-record-ages-of-random-walks.md)
- [Sparre Andersen universal survival theorem](../fluctuation-theory-and-sparre-andersen/sparre-andersen-universal-survival-theorem.md)
- [Universal joint law of record ages for continuous symmetric random walks](universal-joint-record-age-law.md)

## Sources

- S. N. Majumdar and R. M. Ziff, *Universal record statistics of random walks and Lévy flights*, Phys. Rev. Lett. 101 (2008), 050601, Equations (6)–(8), [APS](https://doi.org/10.1103/PhysRevLett.101.050601).
- C. Godrèche, S. N. Majumdar, and G. Schehr, *Record statistics of a strongly correlated time series: random walks and Lévy flights*, J. Phys. A: Math. Theor. 50 (2017), 333001, Section 3.1, [IOP](https://doi.org/10.1088/1751-8121/aa71c1).
