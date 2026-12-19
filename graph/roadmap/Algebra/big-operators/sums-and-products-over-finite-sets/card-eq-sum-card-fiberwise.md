# Counting a finite set by its fibers

Let $\iota$ be a type, let $\beta$ be a type with decidable equality, let $s$ be a finite set of elements of $\iota$, let $t$ be a finite set of elements of $\beta$, and let $f \colon \iota \to \beta$ be a map such that $f(a) \in t$ for every $a \in s$. Then

$$
|s| = \sum_{b \in t} \bigl|\{a \in s : f(a) = b\}\bigr|.
$$

Elements $b \in t$ not in the image of $s$ have empty fiber and contribute $0$; if $s$ is empty, both sides equal $0$.

## Sources

- Mathlib, [`Finset.card_eq_sum_card_fiberwise`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L1017 "Finset.card_eq_sum_card_fiberwise").
