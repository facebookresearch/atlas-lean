# Erdős Problem 818, as a statement

For every real $K > 0$ there are reals $C > 0$ and $c > 0$ such
that every finite set $A$ of integers with $|A| \ge 2$ and $|A + A| \le K|A|$ satisfies
$c|A|^2 / (\log |A|)^C \le |A \cdot A|$. Here $A + A = \{a + b : a, b \in A\}$,
$A \cdot A = \{ab : a, b \in A\}$ and $\log$ is the natural logarithm.

erdosproblems.com/818 states: "This was proved by Solymosi [So09d], in the strong form
$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{\log \lvert A\rvert}$."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
Its refereed source, as erdosproblems.com/818 states in the sentence quoted above, is J. Solymosi,
Adv. Math. 222(2) (2009), 402–408, https://doi.org/10.1016/j.aim.2009.04.006.

## Sources

- J. Solymosi, Bounding multiplicative energy by the sumset, Adv. Math. 222(2) (2009), 402–408, https://doi.org/10.1016/j.aim.2009.04.006; T. F. Bloom, Erdős Problems, Problem #818, https://www.erdosproblems.com/818 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 15394–15398, informal status "proved", last update 2026-04-25).
