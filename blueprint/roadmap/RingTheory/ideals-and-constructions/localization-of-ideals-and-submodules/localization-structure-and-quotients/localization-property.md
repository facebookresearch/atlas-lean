# Localization property of a commutative algebra

Let $R$ be a commutative semiring, $S\subseteq R$ a submonoid and $B$ a commutative $R$-algebra. The property that $B$ is a localization of $R$ at $S$ means: every $s\in S$ maps to a unit; every $b\in B$ satisfies $b\iota(s)=\iota(a)$ for some $a\in R,s\in S$; and $\iota(a)=\iota(a')$ implies $sa=sa'$ for some $s\in S$.

## Sources

- Mathlib 4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L102), IsLocalization; actual declaration and surrounding hypotheses read.
