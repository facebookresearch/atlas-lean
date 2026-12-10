# Scaled backward emission counts of a hidden Markov model

Let $h$ be a hidden Markov model
with a finite set of states $S$, real transition weights $a(s, s')$ and real emission weights
$b(s, o)$, let $x_0, x_1, \dots$ be observations, and let $\tilde\beta_k(t, m)$ be the scaled
backward variables, with
$\bar\beta_k(t, m) = \sum_{j \in S} a(m, j)\, b(j, x_{t+1})\, \tilde\beta_k(t + 1, j)$ and
$d_k(t) = 1/\sum_{i \in S} \bar\beta_k(t, i)$, a quotient by $0$ being read as $0$. For a state
$i$ and a symbol $\gamma$, the scaled backward emission counts $\tilde E_i(\gamma, k, t, m)$, for
$k, t \in \mathbb{N}$ and $m \in S$, are defined by recursion on $k$:
$\tilde E_i(\gamma, 0, t, m) = \tilde\beta_0(t, m)\, [i = m]\, [\gamma = x_t]$ and

$$\tilde E_i(\gamma, k + 1, t, m) = d_k(t) \Bigl(\sum_{n \in S} b(n, x_{t+1})\, a(m, n)\,
\tilde E_i(\gamma, k, t + 1, n) + \bar\beta_k(t, m)\, [i = m]\, [\gamma = x_t]\Bigr),$$

where $[P]$ is $1$ if $P$ holds and $0$ otherwise.

## Sources

- Churbanov and Winters-Hilt, BMC Bioinformatics 9 (2008) 224, Figure 2, lines 20 and 21, and Appendix A, Theorem 4, with $\mathrm{SCORE}(o_t, \gamma) = [\gamma = o_t]$ for discrete emissions (Table 4) and $d_k(t)$ as the proof of Theorem 2 derives it (Figure 2's line 13 prints $\sum_i \beta_t(i)$ for $\sum_i \bar\beta_t(i)$). Figure 2's lines 7–8, which set the value at the last time, are garbled; the value $\tilde\beta_0(t, m)\, [i = m]\, [\gamma = x_t]$ used here is $D_T E_i(\gamma, T, m)$, for the source's $E_i(\gamma, t, m)$ defined before Figure 2, as Theorem 4's $\tilde E_i = D_t E_i$ gives at the last time. The source's time $t + 1$ is the time $t$ here, and $k$ counts the steps after it.
