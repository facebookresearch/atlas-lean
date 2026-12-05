# Single-sweep transition-count program for a hidden Markov model

Let $h$ be a hidden
Markov model with a finite set of states $S$ and real initial weights $\pi$, transition weights
$a$ and emission weights $b$, let $x_0, x_1, \dots$ be observations, let $\mathrm{pred}(m)$ be a
finite set of states for each state $m$, and let $P$ be a finite set of pairs of states. For
$T \in \mathbb{N}$, the program is the computation in the cost monad `TimeM` that builds tables
$\alpha_t(m)$ and $\tau_{i,j}(t, m)$, for $(i, j) \in P$, for $t = 0, \dots, T$, each time from
the tables of the time before:

* $\alpha_0(m) = \pi(m)\, b(m, x_0)$, at $1$ operation per state, and $\tau_{i,j}(0, m) = 0$, at
  no cost;
* $\alpha_{t+1}(m) = \bigl(\sum_{n \in \mathrm{pred}(m)} \alpha_t(n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 1$ operations;
* $\tau_{i,j}(t + 1, m) = \alpha_t(i)\, a(i, m)\, b(m, x_{t+1})\, [m = j] +
  \bigl(\sum_{n \in \mathrm{pred}(m)} \tau_{i,j}(t, n)\, a(n, m)\bigr)\, b(m, x_{t+1})$, at
  $2|\mathrm{pred}(m)| + 5$ operations, where $[m = j]$ is $1$ if $m = j$ and $0$ otherwise.

Each sum is accumulated from $0$ at one multiplication and one addition per term, every other
multiplication and addition costs one operation, and reading weights, observations and table
entries is free. The value is the pair of tables $\alpha_T$ and $\tau(T)$, the latter $0$ at the
pairs outside $P$.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, Eqs. (3)–(4) and the forward procedure of Table 2, which the program evaluates; the source's time $t + 1$ is the time $t$ here.
