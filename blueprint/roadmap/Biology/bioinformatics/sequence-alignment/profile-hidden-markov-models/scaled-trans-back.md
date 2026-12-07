# Scaled backward transition counts of a hidden Markov model

Let $h$ be a hidden Markov
model with a finite set of states $S$, real transition weights $a(s, s')$ and real emission
weights $b(s, o)$, let $x_0, x_1, \dots$ be observations, and let $\tilde\beta_k(t, m)$ be the
scaled backward variables, with
$\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$. For states
$i, j$, the scaled backward transition counts $\tilde T_{i,j}(k, t, m)$, for $k, t \in \mathbb{N}$
and $m \in S$, are defined by recursion on $k$: $\tilde T_{i,j}(0, t, m) = 0$ and

$$\tilde T_{i,j}(k + 1, t, m) = d_k(t) \Bigl(\tilde\beta_k(t + 1, j)\, a(m, j)\, b(j, x_{t+1})\,
[i = m] + \sum_{n \in S} a(m, n)\, \tilde T_{i,j}(k, t + 1, n)\, b(n, x_{t+1})\Bigr),$$

where $[i = m]$ is $1$ if $i = m$ and $0$ otherwise.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 5, 16 and 17, and Appendix A, Theorem 3, with $d_k(t)$ as the proof of Theorem 2 derives it (Figure 2's line 13 prints $\sum_i \beta_t(i)$ for $\sum_i \bar\beta_t(i)$); the source's time $t + 1$ is the time $t$ here, and $k$ counts the steps after it.
