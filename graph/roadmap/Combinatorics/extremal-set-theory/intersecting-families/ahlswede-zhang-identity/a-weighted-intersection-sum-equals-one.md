# A weighted intersection sum equals one

Let the ground set have $n$ elements and decidable equality. Let $A$ be a nonempty family of its subsets that does not contain the empty set. For every subset $S$, let $I(S)$ be the intersection of the members of $A$ contained in $S$, taking it to be empty if there are none. The rational sum over all subsets $S$ of $\#I(S)/(\#S\binom n{\#S})$ is one. For the empty subset the fraction is $0/0$, taken to be zero, so that summand can be omitted.

Source: Mathlib, [`AhlswedeZhang.infSum_eq_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SetFamily/AhlswedeZhang.lean#L430 "AhlswedeZhang.infSum_eq_one").
