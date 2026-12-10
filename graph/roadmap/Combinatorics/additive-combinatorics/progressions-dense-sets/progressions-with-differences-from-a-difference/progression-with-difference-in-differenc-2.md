# Negation of Erdős Problem 1185, as a statement

It is not the case that for every real $\delta > 0$
and every natural number $k \ge 3$ there is a natural number $m \ge 1$ such that for all
sufficiently large natural numbers $N$, whenever $A$ and $B$ are subsets of $\{1, \dots, N\}$
with $|A| \ge \delta N$ and $|B| \ge m$, there are natural numbers $a$ and $d > 0$ such that
$b_1 = b_2 + d$ for some $b_1, b_2 \in B$ and $a + i d \in A$ for every natural number $i < k$.

As of 7 December 2026, the Lean statement `progressionWithDifferenceInDifferenceSet_refuted` is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #1185, https://www.erdosproblems.com/1185 (listed as "solved" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); H. Furstenberg, Recurrence in Ergodic Theory and Combinatorial Number Theory, Princeton University Press (1981), credited on erdosproblems.com/1185, which states: "To disprove this it suffices to give an infinite set $B$ such that $B-B$ is not $2$-intersective, which was provided by Furstenberg [Fu81]."
