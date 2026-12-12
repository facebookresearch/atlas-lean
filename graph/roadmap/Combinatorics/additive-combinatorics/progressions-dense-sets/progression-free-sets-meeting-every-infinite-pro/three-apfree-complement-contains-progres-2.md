# Negation of Erdős Problem 199, as a statement

There is a set $A \subseteq \mathbb{R}$ containing no three-term
arithmetic progression (no $x, y, z \in A$ with $x + z = 2y$ and $x \ne y$) such that for all reals
$a$ and $d \ne 0$ some term $a + nd$, with $n$ a natural number, lies in $A$: the complement
$\mathbb{R} \setminus A$ contains no infinite arithmetic progression $a, a + d, a + 2d, \dots$
with $d \ne 0$.

erdosproblems.com/199 states: "The answer is no, as shown by Baumgartner [Ba75] (whose construction
uses the axiom of choice to provide a basis for $\mathbb{R}$ over $\mathbb{Q}$)."

As of 7 December 2026, the Lean statement `threeAPFreeComplementContainsProgression_refuted` is
proved in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom
check: only `propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Its refereed source, as erdosproblems.com/199 states in
the sentence quoted above, is J. E. Baumgartner, J. Combin. Theory Ser. A 18(2) (1975), 231–233,
https://doi.org/10.1016/0097-3165(75)90016-3.

## Sources

- T. F. Bloom, Erdős Problems, Problem #199, https://www.erdosproblems.com/199 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 3710–3714, informal status "disproved", last update 2026-02-24); J. E. Baumgartner, Partitioning vector spaces, J. Combin. Theory Ser. A 18(2) (1975), 231–233, https://doi.org/10.1016/0097-3165(75)90016-3.
