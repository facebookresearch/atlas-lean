# Negation of the Stanley–Garsia partitionability conjecture, as a statement

There is a finite simplicial complex
on the vertex set $\mathbb{N}$ that is pure and Cohen–Macaulay over $\mathbb{Q}$ but not
partitionable.

Duval, Goeckner, Klivans and Martin constructed explicit pure $3$-dimensional Cohen–Macaulay
simplicial complexes that are not partitionable.

As of 7 December 2026, the Lean statement `cohenMacaulayPartitionable_refuted` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). A. M. Duval, B. Goeckner, C. J. Klivans and J. L. Martin,
A non-partitionable Cohen–Macaulay simplicial complex, Adv. Math. 299 (2016), 381–395, doi
10.1016/j.aim.2016.05.011, write in the abstract of arXiv:1504.04279v3: "A long-standing conjecture
of Stanley states that every Cohen-Macaulay simplicial complex is partitionable. We disprove the
conjecture by constructing an explicit counterexample."

## Sources

- R. P. Stanley, Positivity Problems and Conjectures in Algebraic Combinatorics (1999), Problem 6 (Stanley–Garsia partitionability conjecture); A. M. Duval, B. Goeckner, C. J. Klivans and J. L. Martin, A non-partitionable Cohen-Macaulay simplicial complex, Adv. Math. 299 (2016), 381-395, arXiv:1504.04279, Theorem 3.5 (arXiv numbering): the complex C₃ obtained by gluing three copies of X along A is Cohen-Macaulay and non-partitionable (Theorem 3.4: likewise C₂₅, by the gluing Theorem 3.1); abstract: "We disprove the conjecture by constructing an explicit counterexample", https://arxiv.org/abs/1504.04279.
