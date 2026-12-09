# Number of fixed-cardinality subsets

Let $s$ be a finite set of elements of a type $\alpha$, and let $n\in\mathbb N$. The set of finite subsets of $s$ of cardinality $n$ has cardinality

$$\bigl|\{u\subseteq s:|u|=n\}\bigr|=\binom{|s|}{n}.$$

Here the binomial coefficient is zero when $n>|s|$.

## Sources

- Mathlib, [`Finset.card_powersetCard`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Powerset.lean#L211 "Finset.card_powersetCard").
