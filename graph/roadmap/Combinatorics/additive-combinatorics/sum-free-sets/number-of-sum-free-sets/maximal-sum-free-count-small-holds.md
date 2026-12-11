# Erdős Problem 877 on maximal sum-free sets, as a statement

Let $f_m(n)$ be the
number of maximal sum-free subsets of $\{1, \dots, n\}$. Then $f_m(n) / 2^{n/2} \to 0$ as
$n \to \infty$, that is, $f_m(n) = o(2^{n/2})$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #877, https://www.erdosproblems.com/877 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: T. Łuczak and T. Schoen, On the number of maximal sum-free sets, Proc. Amer. Math. Soc. 129 (2001), 2205-2207, abstract: {1, 2, …, n} contains at most 2^{n/2 - 2^{-28} n} maximal sum-free subsets, provided n is large enough; erdosproblems.com/877: this resolves the question, and Balogh, Liu, Sharifzadeh and Treglown later proved f_m(n) = 2^{(1/4 + o(1)) n}, https://doi.org/10.1090/S0002-9939-00-05815-9.
