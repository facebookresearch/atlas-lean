# Negation of the Servedio–Tan–Verbin conjecture, as a statement

Order $\{0,1\}^n$ coordinatewise with
$0 < 1$, and write $\deg f$ for the Boolean degree of a function $f : \{0,1\}^n \to \{0,1\}$. It
is not the case that for every real $\varepsilon > 0$ there is a natural number $C$ such that for
every $n \in \mathbb{N}$ and every monotone $f : \{0,1\}^n \to \{0,1\}$ there are a set $J$ of at
most $(\deg f + 2)^C$ coordinates and a function $g : \{0,1\}^n \to \{0,1\}$ that depends only on
the coordinates in $J$ such that $f(x) \ne g(x)$ for at most $\varepsilon 2^n$ points
$x \in \{0,1\}^n$.

As of 7 December 2026, the Lean statement `servedioTanVerbinConjecture_refuted` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- R. O'Donnell, Open Problems in Analysis of Boolean Functions (2012), arXiv:1204.6447, Problem 24 (Servedio–Tan–Verbin Conjecture); D. M. Kane, A low-depth monotone function that is not an approximate junta, arXiv:1206.6541 (2012); recorded as "RESOLVED (in the negative) by Daniel Kane, 2012" in O'Donnell's list, Problem 24, Kane, Theorem 2: there is a constant ε > 0 such that for every d there are k = exp(Ω(√d)) and a monotone f : {0,1}ⁿ → {0,1} computed by a depth-d decision tree (so deg f ≤ d) that disagrees with every k-junta on at least an ε-fraction of inputs, https://arxiv.org/abs/1206.6541.
