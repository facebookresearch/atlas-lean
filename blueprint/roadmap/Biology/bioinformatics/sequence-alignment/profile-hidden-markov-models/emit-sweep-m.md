# Single-sweep emission-count program for a hidden Markov model

Let $h$ be a hidden Markov
model with a finite set of states $S$ and real initial weights $\pi$, transition weights $a$ and
emission weights $b$, let $x_0, x_1, \dots$ be observations, let $\mathrm{pred}(m)$ be a finite
set of states for each state $m$, and let $P$ be a finite set of pairs $(i, \gamma)$ of a state
and a symbol. For $T \in \mathbb{N}$, the program is the computation in the cost monad `TimeM`
that builds tables $\alpha_t(m)$ and $\varepsilon_{i,\gamma}(t, m)$, for $(i, \gamma) \in P$, for
$t = 0, \dots, T$, each time from the tables of the time before:

* $\alpha_0(m) = \pi(m)\, b(m, x_0)$, at $1$ operation per state, and
  $\varepsilon_{i,\gamma}(0, m) = \alpha_0(m)\, [i = m]\, [\gamma = x_0]$, at $2$ operations per
  state and pair;
* $\alpha_{t+1}(m) = \bigl(\sum_{n \in \mathrm{pred}(m)} \alpha_t(n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 1$ operations;
* $\varepsilon_{i,\gamma}(t + 1, m) = \alpha_{t+1}(m)\, [i = m]\, [\gamma = x_{t+1}] +
  \bigl(\sum_{n \in \mathrm{pred}(m)} \varepsilon_{i,\gamma}(t, n)\, a(n, m)\bigr)\,
  b(m, x_{t+1})$, at $2|\mathrm{pred}(m)| + 4$ operations, where $[P]$ is $1$ if $P$ holds and
  $0$ otherwise.

Each sum is accumulated from $0$ at one multiplication and one addition per term, every other
multiplication and addition costs one operation, and reading weights, observations and table
entries is free. The value is the pair of tables $\alpha_T$ and $\varepsilon(T)$, the latter $0$
at the pairs outside $P$.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Methods, Eqs. (5)–(6), with the "=" of Eq. (6) read as "+", and the forward procedure of Table 2, which the program evaluates; the source's time $t + 1$ is the time $t$ here.
