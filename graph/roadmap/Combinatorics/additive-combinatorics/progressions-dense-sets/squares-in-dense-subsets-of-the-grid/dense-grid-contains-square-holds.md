# Erdős Problem 658, as a statement

For every real number $\delta > 0$ there is a natural number $N_0$
such that for every $N \ge N_0$, every set $A \subseteq \{1, \dots, N\}^2$ of pairs of natural
numbers with $|A| \ge \delta N^2$ contains the four vertices $(a, b)$, $(a + d, b)$, $(a, b + d)$
and $(a + d, b + d)$ of an axis-parallel square, for some natural numbers $a$, $b$ and $d \ge 1$.

erdosproblems.com/658 states (as read on 29 November 2026): "This qualitative statement follows from
the density Hales-Jewett theorem proved by Furstenberg and Katznelson [FuKa91]. A quantitative proof
(yet with very poor bounds) was given by Solymosi [So04]."

As of 7 December 2026, the Lean statement `denseGridContainsSquare_holds` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #658, https://www.erdosproblems.com/658 (read 29 November 2026); Hillel Furstenberg and Yitzhak Katznelson, A density version of the Hales-Jewett theorem, J. Anal. Math. (1991), 64-119; J. Solymosi, Combin. Probab. Comput. (2004).
