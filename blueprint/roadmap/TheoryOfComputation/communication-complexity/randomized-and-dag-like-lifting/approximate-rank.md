# Approximate rank and the log-approximate-rank conjecture

For a sign matrix $F \in \{\pm 1\}^{X \times Y}$ and $0 \le \varepsilon < 1$, the **$\varepsilon$-approximate rank** is

$$
\operatorname{rank}_{\varepsilon}(F) = \min\bigl\{ \operatorname{rank}(M) : M \in \mathbb{R}^{X \times Y},\ |M(x,y) - F(x,y)| \le \varepsilon \ \forall x, y \bigr\}.
$$

It bounds private-coin and randomized communication complexity from below: [approximate rank lower bounds](approx-rank-of-private-coins.md).

Remark: the **log-approximate-rank conjecture** (Lee–Shraibman) asserted that randomized communication complexity is at most polynomial in the logarithm of approximate rank, $R^{cc}_{1/3}(f) \le \operatorname{poly}(\log \operatorname{rank}_{1/3}(F))$ for $F = (-1)^{f}$; [Chattopadhyay, Mande and Sherif refuted it](cms-log-approx-rank.md).

## Sources

- T. Lee, A. Shraibman, "Lower bounds in communication complexity", Foundations and Trends in Theoretical Computer Science 3 (2009).
- A. Chattopadhyay, N. S. Mande, S. Sherif, "The log-approximate-rank conjecture is false", STOC (2019); Journal of the ACM 67 (2020).
