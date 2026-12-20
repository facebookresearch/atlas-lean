# Counting by summing indicators

Let $S$ be a finite subset of a type $I$ and let $P$ be a decidable
predicate on $I$. For $i\in I$, write $b_i=1$ if $P(i)$ holds and
$b_i=0$ otherwise. Then the number of elements of $S$ satisfying $P$ is

$$
\bigl|\{i\in S:P(i)\}\bigr|=\sum_{i\in S}b_i.
$$

The sum is in the natural numbers. For $S=\varnothing$ both sides are zero.

## Sources

- Mathlib, `Finset.card_filter` in `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise`.
