# Erdős Problem 777, third question, as a statement

For every real $\varepsilon > 0$
there is a real $\delta > 0$ such that for every $n$, every family $F$ of subsets of
$\{0, \dots, n - 1\}$ with more than $|F|^{2 - \delta}$ comparable pairs (ordered pairs $(A, B)$
of members of $F$ with $A \subsetneq B$) satisfies $|F| < (2 + \varepsilon)^{n/2}$.

According to erdosproblems.com/777 this follows from the case $k = 1$ of Theorem 1.4 of Alon and
Frankl, conjectured by Daykin and Erdős: there is $\beta > 0$ such that for every $\eta > 0$, a
family of $m = 2^{(1/2 + \eta) n}$ subsets of an $n$-element set has $O(m^{2 - \beta \eta^2})$
comparable pairs.

## Sources

- T. F. Bloom, Erdős Problems, Problem #777, https://www.erdosproblems.com/777 (listed as "solved (Lean)" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); resolution: Noga Alon and Péter Frankl, The maximum number of disjoint pairs in a family of subsets, Graphs Combin. 1 (1985), 13-21; Noga Alon, Shagnik Das, Roman Glebov and Benny Sudakov, Comparable pairs in families of sets, J. Combin. Theory Ser. B (2015), 164-185, arXiv:1411.4196, Alon-Frankl Theorem 1.4: for every k ≥ 1 there is β(k) > 0 such that for m = 2^{(1/(k+1) + δ)n}, c(n, m) < (1 - 1/k) C(m, 2) + O(m^{2 - β δ^{k+1}}), the case k = 1 conjectured by Daykin and Erdős; Alon-Frankl Section 6, Example 6.1: the sets meeting the second half of [n] in at most d elements or missing at most d elements of the first half form a family of Θ(n^d 2^{n/2}) sets with a constant fraction of comparable pairs, disproving a conjecture of Erdős; erdosproblems.com/777: Alon and Frankl answer the third question in the affirmative and the second in the negative, and an affirmative answer to the first follows from Theorem 1.4 and Corollary 1.5 of Alon, Das, Glebov and Sudakov, https://www.erdosproblems.com/777.
