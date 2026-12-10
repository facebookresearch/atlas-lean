# Erdős Problem 748 on the number of sum-free sets, as a statement

Let $f(n)$ be the
number of sum-free subsets of $\{1, \dots, n\}$, that is, of sets $A \subseteq \{1, \dots, n\}$
with no $a, b, c \in A$ satisfying $a = b + c$ (the case $b = c$ included). Then
$\log_2 f(n) / n \to 1/2$ as $n \to \infty$, that is, $f(n) = 2^{(1 + o(1)) n / 2}$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #748, https://www.erdosproblems.com/748 (listed as "proved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: B. Green, The Cameron-Erdős conjecture, Bull. London Math. Soc. 36 (2004), 769-778; A. A. Sapozhenko, The Cameron-Erdős conjecture, Dokl. Akad. Nauk 393 (2003), 749-752, abstract of arXiv:math/0304058 (Green): the number of sum-free subsets of {1, …, N} is O(2^{N/2}); erdosproblems.com/748: true, in fact f(n) ≪ 2^{n/2} (Green; Sapozhenko), with the trivial lower bound from subsets of the upper half, https://arxiv.org/abs/math/0304058.
