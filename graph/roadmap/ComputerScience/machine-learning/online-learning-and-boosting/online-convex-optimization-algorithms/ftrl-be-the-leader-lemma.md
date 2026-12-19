# Be-the-leader: FTRL regret is at most regularizer range plus stability

For every run $(x_t)$ of [FTRL](follow-the-regularized-leader.md) on $K$ with regularizer $\psi$ and losses $(\ell_t)$, every $u \in K$ and every $T$,

$$
\sum_{t<T}(\ell_t(x_t) - \ell_t(u)) \le \psi(u) - \psi(x_0) + \sum_{t<T}\big(\ell_t(x_t) - \ell_t(x_{t+1})\big).
$$

## Sources

- Elad Hazan, "Introduction to Online Convex Optimization", 2nd ed., MIT Press, 2022, Lemmas 5.3 and 5.4.
- Francesco Orabona, "A Modern Introduction to Online Learning", lecture notes, 2019.
