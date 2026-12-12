# Erdős Problem 1027, as a statement

For every real $c > 0$ there is a real $\delta > 0$ such that, for
all sufficiently large $n$, every finite family $F$ of finite sets of natural numbers, each of
size $n$, with $|F| \le c \cdot 2^n$ and with union $X$, has at least $\delta \cdot 2^{|X|}$
subsets $B \subseteq X$ that meet every member of $F$ and contain none of them.

As of 7 December 2026, the Lean statement `manyTransversalNonCoverSets_holds` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #1027, https://www.erdosproblems.com/1027 (listed as "proved" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); K. Chan, proof in the erdosproblems.com/1027 comments; erdosproblems.com/1027: 'This is true, and a proof was given in the comment section by Koishi Chan', https://www.erdosproblems.com/1027.
