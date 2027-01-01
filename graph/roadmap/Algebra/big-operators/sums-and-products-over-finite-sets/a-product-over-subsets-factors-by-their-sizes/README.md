# A product over subsets factors by their sizes

Let $A$ be a set, $S\subseteq A$ finite, and $f$ a function from finite subsets of $A$ into a commutative monoid. The product of $f(T)$ over all $T\subseteq S$ equals the product, for $j=0,\ldots,|S|$, of the products of $f(T)$ over the $j$-element subsets of $S$. For $S=\varnothing$ the sole subset and the sole size class both give the factor $f(\varnothing)$.

## Idea

Think of the subsets as cards sorted into bins labelled by cardinality. Every card goes into exactly one bin, including the card for the empty subset. Multiplying one bin at a time therefore neither repeats nor loses a factor.

Source: Mathlib, [`Finset.prod_powerset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Powerset.lean#L54 "Finset.prod_powerset").

## Statements

- [A product over subsets factors by their sizes](statement.md)
