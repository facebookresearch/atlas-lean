# Ladder epochs, ladder heights, and first-passage survival time

For a real-valued i.i.d. random walk $S_n = \sum_{j=1}^n X_j$, the strict ascending ladder epochs record the successive times at which the walk sets a new strict maximum, while the first-passage time $\tau$ records its first non-positive visit.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$, and set $S_0 = 0$ and $S_n = \sum_{j=1}^n X_j$ for $n \ge 1$. The **strict ascending ladder epochs** $(\tau_k^+)_{k \ge 0}$ are defined inductively in $\mathbb{N} \cup \{\infty\}$ by $\tau_0^+ = 0$ and

$$
\tau_{k+1}^+ = \inf\{n > \tau_k^+ : S_n > S_{\tau_k^+}\} \qquad (k \ge 0),
$$

with $\inf \emptyset = \infty$ and convention $\tau_{k+1}^+ = \infty$ whenever $\tau_k^+ = \infty$. On the event $\{\tau_k^+ < \infty\}$, the **$k$-th strict ascending ladder height** is $H_k^+ = S_{\tau_k^+}$. Analogously, the **weak descending first-passage time** (the first step at which the walk returns to or crosses below the origin) is

$$
\tau = \inf\{n \ge 1 : S_n \le 0\},
$$

and the **$n$-step survival probability** is $q_n = \mathbb{P}(\tau > n) = \mathbb{P}(S_1 > 0, \dots, S_n > 0)$ for $n \ge 1$, with $q_0 = 1$.

## Remarks

Each $\tau_k^+$ and $\tau$ is a stopping time for the natural filtration $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$. By the strong Markov property of i.i.d. sequences, the consecutive increments $(\tau_{k+1}^+ - \tau_k^+, H_{k+1}^+ - H_k^+)$ up to the first infinite ladder epoch are i.i.d. copies of the (possibly defective) pair $(\tau_1^+, H_1^+)$.

## Depends on

- [Partial sums of a random walk](../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Strong Markov property for i.i.d. sequences: the post-stopping-time sequence is i.i.d](../../strong-markov-property-of-i-i-d-sequences/strong-markov-iid-post-stopping-time-seq.md)

## Proof depends on

- [Partial sums of a random walk](../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)
- [Strong Markov property for i.i.d. sequences: the post-stopping-time sequence is i.i.d](../../strong-markov-property-of-i-i-d-sequences/strong-markov-iid-post-stopping-time-seq.md)

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
- F. Spitzer, *Principles of Random Walk*, 2nd ed., Graduate Texts in Mathematics 34, Springer (1976), Chapter IV, [Springer](https://doi.org/10.1007/978-1-4757-4229-9).
