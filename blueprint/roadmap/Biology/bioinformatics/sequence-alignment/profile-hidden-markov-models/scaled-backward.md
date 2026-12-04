# Scaled backward variables of a hidden Markov model

Let $h$ be a hidden Markov model with
a finite set of states $S$, real transition weights $a(s, s')$ and real emission weights
$b(s, o)$, and let $x_0, x_1, \dots$ be observations. The scaled backward variables
$\tilde\beta_k(t, m)$, for $k, t \in \mathbb{N}$ and $m \in S$, are defined by recursion on $k$:
$\tilde\beta_0(t, m) = 1/|S|$ and

$$\tilde\beta_{k+1}(t, m) = d_k(t)\, \bar\beta_k(t, m),$$

where $\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 3, 12, 13 and 22, with $d_k(t) = 1/\sum_i \bar\beta_k(t, i)$ as the proof of Theorem 2 in Appendix A derives it (Figure 2's line 13, like the first line of that proof, prints $\sum_i \beta_t(i)$); the source's time $t + 1$ is the time $t$ here, and $k$ counts the steps after it.
