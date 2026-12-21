# Sum over a union of pairwise disjoint finite sets

Let $M$ be an additive commutative monoid, let $s$ be a finite set of indices, and for each $x \in s$ let $t_x$ be a finite subset of a set $\iota$, such that $t_x$ and $t_{x'}$ are disjoint whenever $x, x' \in s$ are distinct. Then for every $f \colon \iota \to M$,

$$\sum_{i \in \bigcup_{x \in s} t_x} f(i) = \sum_{x \in s} \sum_{i \in t_x} f(i).$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Finset.sum_biUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean#L230 "Finset.sum_biUnion"), the additive form of `Finset.prod_biUnion`.
