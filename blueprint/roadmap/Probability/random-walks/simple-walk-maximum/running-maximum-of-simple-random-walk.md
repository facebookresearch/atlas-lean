# Running maximum of a fair simple random walk

The fair simple random walk moves one unit up or down with equal probability at each step. This page defines the walk, its running maximum $M_n$, and its first passage time $T_a$ to a positive level $a$. It also records that every path of fixed length $n$ is equally likely. That uniformity lets later pages compute laws of $M_n$ by counting lattice paths.

## Definition

Let $(\Omega,\mathcal{F},\mathbb{P})$ be a probability space carrying an infinite sequence $\xi_1,\xi_2,\dots$ of independent random variables taking values in $\{-1,+1\}$, with

$$
\mathbb{P}(\xi_i = +1) = \mathbb{P}(\xi_i = -1) = \tfrac12, \qquad i \ge 1.
$$

**Fair simple random walk.** Set $S_0 = 0$ and, for every integer $n \ge 1$,

$$
S_n = \xi_1 + \xi_2 + \dots + \xi_n .
$$

**Running maximum.** For every integer $n \ge 0$,

$$
M_n = \max_{0 \le k \le n} S_k .
$$

The index range includes $k = 0$, so $M_0 = 0$.

**First passage time.** For an integer level $a \ge 1$,

$$
T_a = \min\{k \ge 0 : S_k = a\},
$$

with the convention $\min \emptyset = +\infty$. Then $T_a$ takes values in $\{1,2,\dots\} \cup \{+\infty\}$. Since $S_0 = 0 < a$, the value $T_a = 0$ never occurs. This page does not claim that $T_a < \infty$ almost surely; that recurrence statement is a separate result.

## Basic properties

These facts follow directly from the definitions, for each integer $n \ge 0$ and each integer $a \ge 1$.

**Range and parity.** $|S_k - S_{k-1}| = 1$ for $k \ge 1$, so $S_k \equiv k \pmod 2$ and $|S_k| \le k$. The maximum $M_n$ is an integer with

$$
\max(0, S_n) \le M_n \le n .
$$

It is nondecreasing in $n$ and increases by at most one per step: $M_{n+1} - M_n \in \{0,1\}$.

**Passage time and maximum.** Steps have size one, so the walk cannot jump over level $a$. Hence

$$
\{T_a \le n\} = \{M_n \ge a\}.
$$

In particular, $\{T_a \le n\}$ depends only on $\xi_1,\dots,\xi_n$, so $T_a$ is a stopping time for the natural filtration $\mathcal{F}_n = \sigma(\xi_1,\dots,\xi_n)$. A finite value of $T_a$ satisfies $T_a \ge a$ and $T_a \equiv a \pmod 2$.

**Uniform law on paths.** Fix $n \ge 1$. Each step pattern $\varepsilon = (\varepsilon_1,\dots,\varepsilon_n) \in \{-1,+1\}^n$ satisfies

$$
\mathbb{P}(\xi_1 = \varepsilon_1,\dots,\xi_n = \varepsilon_n) = \prod_{i=1}^{n} \tfrac12 = 2^{-n}.
$$

The map from $\varepsilon$ to the lattice path $(0, \varepsilon_1, \varepsilon_1+\varepsilon_2, \dots, \varepsilon_1+\dots+\varepsilon_n)$ is a bijection onto the paths of length $n$ with steps $\pm 1$ that start at $0$. So $(S_k)_{0 \le k \le n}$ is uniformly distributed on these $2^n$ paths. Every event $A$ that depends only on $(S_0,\dots,S_n)$, such as $\{M_n \ge a\}$ or $\{M_n \ge a,\ S_n = b\}$, has probability

$$
\mathbb{P}(A) = \frac{\#\{\text{paths of length } n \text{ in } A\}}{2^n}.
$$

The denominator $2^n$ is never zero. For $n = 0$ there is one path, and $\mathbb{P}(M_0 = 0) = 1$.

## Remarks

The path count in property 3 is the reason the reflection (ballot) argument works. Reflecting a path after $T_a$ is a bijection between path sets, so it preserves probabilities exactly. The distribution of $M_n$ that comes out of this argument belongs on a separate theorem page. The walk is fair; with unequal step probabilities, paths that have different endpoints no longer have equal weight, and the counting identity fails.

## Depends on

None.

## Proof depends on

- [Joint law of a finite independent family](../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)

## Sources

- Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, [The Simple Random Walk, The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html).
- William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
