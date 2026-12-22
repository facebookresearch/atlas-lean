# Grouping a product over subsets by size

Let $S$ be a finite set and let $f$ take finite subsets to a commutative monoid. To multiply $f(U)$ over all subsets $U$ of $S$, one may first multiply over subsets of each size $j$ and then multiply these results for $0\le j\le |S|$, where $|S|$ is the number of elements of $S$. If $S=\varnothing$, its power set has one member, the empty subset, so both products have the single factor $f(\varnothing)$.

## Idea

For a two-element set the blocks have sizes one, two and one: the empty subset, the two singletons and the whole set.

## Statements

- [Grouping a product over subsets by size](statement.md) — `Finset.prod_powerset`.
