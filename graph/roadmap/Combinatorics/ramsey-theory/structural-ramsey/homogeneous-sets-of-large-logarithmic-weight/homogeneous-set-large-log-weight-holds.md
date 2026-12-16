# Erdős Problem 191, as a statement

For every real $C > 0$ there is an
$N$ such that for every $n \ge N$ and every graph $G$ on the natural numbers there is a finite
set $X \subseteq \{2, \dots, n\}$ that is a clique or an independent set of $G$ and satisfies
$\sum_{x \in X} 1 / \log x \ge C$.

Rödl proved this, and Conlon, Fox and Sudakov later showed that the best such $X$ has weight at
least $2^{-8} \log \log \log n$ for large $n$, which is sharp by Rödl's construction.

## Sources

- T. F. Bloom, Erdős Problems, Problem #191, https://www.erdosproblems.com/191 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: V. Rödl, On homogeneous sets of positive integers, J. Combin. Theory Ser. A 102 (2003), 229-240, erdosproblems.com/191: proved by Rödl [Ro03]; Conlon, Fox and Sudakov (2013) gave the sharp bound 2^{-8} log log log n, https://doi.org/10.1016/S0097-3165(03)00026-8.
