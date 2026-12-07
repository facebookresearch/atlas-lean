# Erdős Problem 729 holds: smooth denominators of $n!/(a!\,b!)$

For every real number $C > 0$ there is a natural number $K \ge 3$
such that there are infinitely many triples $(a, b, n)$ of positive integers with
$a + b > n + C \log n$ for which no prime $p > K$ divides the denominator of the rational number
$n! / (a! \, b!)$ in lowest terms.

erdosproblems.com/729 states (as read on 28 November 2026): "This has been proved in the affirmative by
Barreto and Leeham, using ChatGPT and Aristotle, with a modification of the argument used for [728]."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- Erdős Problem #729, https://www.erdosproblems.com/729 (read 28 November 2026).
- P. Erdős, R. L. Graham, I. Z. Ruzsa and E. G. Straus, *On the prime factors of $\binom{2n}{n}$*, Mathematics of Computation 29 (1975), 83–92.
