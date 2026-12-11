# Negation of Erdős Problem 965, as a statement

It is not the case that for every colouring of the real
numbers with two colours there is a set $A \subseteq \mathbb{R}$ of cardinality $\aleph_1$ such
that all sums $a + b$ with $a, b \in A$ and $a \ne b$ have the same colour.

Komjáth, and independently Soukup and Weiss, constructed in ZFC a $2$-colouring of $\mathbb{R}$
such that for every uncountable $A \subseteq \mathbb{R}$, in particular every $A$ of cardinality
$\aleph_1$, the sums $a + b$ of distinct $a, b \in A$ take both colours.

As of 7 December 2026, the Lean statement `alephOneMonochromaticPairSums_refuted` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). D. Fernández-Bretón and A. Rinot, Strong failures of
higher analogs of Hindman's theorem, Trans. Amer. Math. Soc. 369 (2017), 8939–8966, doi
10.1090/tran/7131, §1, state that Komjáth (Real Anal. Exchange 41 (2016), 227–231), and
independently Soukup and Weiss, proved $\mathbb{R} \nrightarrow [\omega_1]^{\mathrm{FS}_n}_2$ for
every integer $n \ge 2$.

## Sources

- T. F. Bloom, Erdős Problems, Problem #965, https://www.erdosproblems.com/965; P. Komjáth, A certain 2-coloring of the reals, Real Anal. Exchange (2016), 227-231, erdosproblems.com/965: Komjáth, and independently Soukup and Weiss, proved without the continuum hypothesis that some 2-colouring of ℝ makes the sums of k distinct elements of any uncountable A ⊆ ℝ non-monochromatic, for every k ≥ 1 (the case k = 2 disproves the question), https://www.erdosproblems.com/965.
