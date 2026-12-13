# Erdős Problem 645, as a statement

For every colouring of the positive integers with two colours
there are positive integers $x$ and $d$ with $d > x$ such that $x$, $x + d$ and $x + 2d$ all
have the same colour.

Brown and Landman proved more: for every increasing function $f$ there is such a monochromatic
progression with $d > f(x)$. Erdős Problems also records a short argument of Alweiss.

As of 7 December 2026, the Lean statement `monochromaticProgressionLargeDifference_holds` is proved
in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). T. C. Brown and B. M. Landman, Monochromatic arithmetic
progressions with large differences, Bull. Austral. Math. Soc. 60 (1999), 21–35, doi
10.1017/S0004972700033293, give upper and lower bounds for $w(f, 3, 2)$, the least $w$, if it
exists, such that every $2$-colouring of $\{1, \dots, w\}$ has a monochromatic progression $\{a, a +
d, a + 2d\}$ with $d \ge f(a)$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #645, https://www.erdosproblems.com/645; T. C. Brown and B. M. Landman, Monochromatic arithmetic progressions with large differences, Bull. Austral. Math. Soc. (1999), 21-35, erdosproblems.com/645: first proved by Brown and Landman, with d > f(x) for any increasing f; the page records a short argument of Alweiss, https://www.erdosproblems.com/645.
