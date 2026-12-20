# Grouping a product over subsets by size

Let $S$ be a finite set and let $f$ take finite subsets to a commutative monoid. To multiply $f(U)$ over all subsets $U$ of $S$, one may first multiply over subsets of each size $j$ and then multiply these results for $0\le j\le |S|$, where $|S|$ is the number of elements of $S$. If $S=\varnothing$, its power set has one member, the empty subset, so both products have the single factor $f(\varnothing)$.

Source: Mathlib, [`Finset.prod_powerset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Powerset.lean#L54 "Finset.prod_powerset").
