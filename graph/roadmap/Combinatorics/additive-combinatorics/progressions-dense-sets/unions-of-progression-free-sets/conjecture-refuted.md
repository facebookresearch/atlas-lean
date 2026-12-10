# Negation of Erdős Problem 847, as a statement

Call a set of natural numbers 3AP-free if it contains no
$a, b, c$ with $a + c = 2b$ and $a \ne b$. There is an infinite set $A$ of natural numbers such
that, for some real number $\varepsilon > 0$, every finite subset $B \subseteq A$ has a 3AP-free
subset of size at least $\varepsilon |B|$, but $A$ is not the union of finitely many 3AP-free sets
of natural numbers.

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
C. Reiher, V. Rödl and M. Sales, “Colouring versus density in integers and Hales–Jewett cubes”, J.
Lond. Math. Soc. (2) 110(5) (2024), e12987, doi:10.1112/jlms.12987, state as Theorem 1.4: “For every
integer $k\geqslant 3$ and real $\mu \in (0,\frac{k-1}{k})$, there is a set of natural numbers
$X=X(k,\mu)\subseteq \mathbb {N}$ such that (i) for every $r\geqslant 1$, every $r$-colouring of $X$
contains a monochromatic $\operatorname{AP}_k$, (ii) but every finite subset $Y\subseteq X$ contains
a subset $Z\subseteq Y$ of size $|Z|\geqslant \mu |Y|$ without an $\operatorname{AP}_k$.”

## Sources

- Christian Reiher, Vojtěch Rödl, and Marcelo Sales, Colouring versus density in integers and Hales–Jewett cubes, Journal of the London Mathematical Society (2024), e12987, https://doi.org/10.1112/jlms.12987.
