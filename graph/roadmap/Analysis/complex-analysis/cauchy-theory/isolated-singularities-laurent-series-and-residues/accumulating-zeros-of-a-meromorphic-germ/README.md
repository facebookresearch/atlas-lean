# Accumulating zeros of a meromorphic germ

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space and $f:K\to E$. Assume $f$ is meromorphic at $x$. Every punctured neighbourhood of $x$ contains a zero of $f$ if and only if $f$ vanishes throughout some punctured neighbourhood of $x$.

## Idea

After a pole is cleared, the first nonzero analytic coefficient would keep the function nonzero sufficiently close to the centre. Thus a sequence of distinct zeros rules out such a coefficient.

## Statements

- [Vanishing on a punctured neighbourhood](vanishing-on-a-punctured-neighbourhood.md) (`MeromorphicAt.frequently_zero_iff_eventuallyEq_zero`)

## In Mathlib

- [Propagating infinite order for a globally meromorphic map over the real or complex field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/RCLike.lean#L40 "Meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall") (`Mathlib/Analysis/Meromorphic/RCLike`, `Meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall`)
