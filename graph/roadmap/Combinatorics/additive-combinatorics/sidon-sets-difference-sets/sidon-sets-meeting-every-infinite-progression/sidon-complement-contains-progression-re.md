# Negation of Erdős Problem 198, as a statement

It is not the case that the complement of every Sidon set
$A \subseteq \mathbb{N}$ contains an infinite arithmetic progression: there is a Sidon set
$A \subseteq \mathbb{N}$ such that for all natural numbers $a$ and $d \ge 1$ some term $a + kd$,
$k \in \mathbb{N}$, lies in $A$. Here $A$ is Sidon when $w + x = y + z$ with $w, x, y, z \in A$
forces $\{w, x\} = \{y, z\}$.

erdosproblems.com/198 states: "AlphaProof has found the following explicit construction:
$A = \{ (n+1)!+n : n\geq 0\}$. This is a Sidon set, and intersects every arithmetic progression,
since for any $a,d\in \mathbb{N}$, $(a+d+1)!+(a+d)\in A$, and $d$ divides $(a+d+1)!+d$." The site
also describes a lacunary construction that it calls "implicit in [Ba75]", J. E. Baumgartner's
paper.

As of 7 December 2026, the Lean statement `sidonComplementContainsProgression_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #198, https://www.erdosproblems.com/198 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 3691–3695, informal status "disproved", last update 2025-11-23); J. E. Baumgartner, Partitioning vector spaces, J. Combin. Theory Ser. A 18(2) (1975), 231–233, https://doi.org/10.1016/0097-3165(75)90016-3, cited there for the implicit construction.
