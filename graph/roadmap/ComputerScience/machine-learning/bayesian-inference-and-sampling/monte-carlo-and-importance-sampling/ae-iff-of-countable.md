# Almost everywhere on a countable set

Let $X$ be at most countable. Suppose $\mu$ assigns values in $[0,\infty]$ to all subsets
of $X$, vanishes on the empty set, is monotone under inclusion and is countably subadditive
on pairwise disjoint sequences. For any property $P$ of points of $X$,

$$
\mu(\{x\in X:\neg P(x)\})=0
\quad\Longleftrightarrow\quad
\forall x\in X,\quad \mu(\{x\})\ne 0\ \Longrightarrow\ P(x).
$$

Thus the test for $P$ to hold [almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
uses only the points of positive mass. There is no measurability condition on $P$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`MeasureTheory.ae_iff_of_countable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L159-L161)
  and the [assumptions on the set function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/OuterMeasure/Defs.lean#L64-L68).
