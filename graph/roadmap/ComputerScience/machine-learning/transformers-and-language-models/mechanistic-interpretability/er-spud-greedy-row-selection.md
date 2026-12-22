# Greedy selection of independent ER-SpUD candidates

Let $p$ and $n$ be positive integers with $n\le p$, and let $S$ be a finite subset of $\mathbb R^p$ whose real linear span has dimension at least $n$. Fix a strict total order $\prec$ on $S$ for breaking ties. Initialize the remaining set to $S$ and the selected list to the empty list. While the list has fewer than $n$ vectors, remove the $\prec$-least vector among the remaining vectors with the fewest nonzero coordinates. Append the removed vector if it is outside the real linear span of the current list, taking the span of the empty list to be $\{0\}$. The greedy row-selection output for this order is the list of $n$ vectors in the order in which they were appended. The remaining set cannot be exhausted before the list reaches length $n$: every removed vector lies in the span of the current list, so exhaustion would make that list span $S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. Spielman, H. Wang, and J. Wright, “Exact Recovery of Sparsely-Used Dictionaries,” Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published proceedings version, Section 5.2, algorithm Greedy, steps 1–2, p. 37.7. https://proceedings.mlr.press/v23/spielman12.html
